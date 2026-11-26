module
public import Std

@[expose] public section

/-! Words and zero-error codes for the seven-cycle confusability channel. -/
namespace C7

abbrev Word := List (Fin 7)
abbrev Language := List Word

/-- Distinct vertices of the seven-cycle that are not joined by an edge. -/
def symbolFar (x y : Fin 7) : Bool :=
  decide (x ≠ y ∧ (x.val + 1) % 7 ≠ y.val ∧ (y.val + 1) % 7 ≠ x.val)

/-- Two words can be distinguished in at least one common coordinate. -/
def wordFar : Word → Word → Bool
  | x :: u, y :: v => symbolFar x y || wordFar u v
  | _, _ => false

def Cross (A B : Language) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, wordFar u v = true

structure Code (A : Language) (d n : Nat) : Prop where
  width : ∀ u ∈ A, u.length = d
  count : A.length = n
  separate : A.Pairwise (fun u v => wordFar u v = true)

theorem wordFar_swap (u v : Word) : wordFar u v = wordFar v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons x u ih =>
    cases v with
    | nil => rfl
    | cons y v => simp [wordFar, ih v, symbolFar, ne_comm, and_comm]

@[simp] theorem wordFar_self (u : Word) : wordFar u u = false := by
  induction u <;> simp [wordFar, symbolFar, *]

theorem Code.nodup {A : Language} {d n : Nat} (h : Code A d n) : A.Nodup :=
  h.separate.imp fun far e => by subst e; simp at far

theorem Cross.swap {A B} (h : Cross A B) : Cross B A := by
  intro v hv u hu
  rw [wordFar_swap]
  exact h u hu v hv

theorem far_left {u v : Word} (s t : Word) (h : wordFar u v = true) :
    wordFar (u ++ s) (v ++ t) = true := by
  induction u generalizing v with
  | nil => cases v <;> simp [wordFar] at h
  | cons x u ih =>
    cases v with
    | nil => simp [wordFar] at h
    | cons y v =>
      simp only [wordFar, Bool.or_eq_true] at h
      simp only [List.cons_append, wordFar, Bool.or_eq_true]
      exact h.imp_right (ih (v := v))

theorem far_right {s t : Word} (u v : Word) (len : u.length = v.length)
    (h : wordFar s t = true) : wordFar (u ++ s) (v ++ t) = true := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp [wordFar, ih v len]

def rectangle (A B : Language) : Language :=
  A.flatMap fun u => B.map fun v => u ++ v

theorem mem_rectangle {w : Word} {A B : Language} :
    w ∈ rectangle A B ↔ ∃ u ∈ A, ∃ v ∈ B, u ++ v = w := by
  simp [rectangle]

theorem length_rectangle (A B : Language) :
    (rectangle A B).length = A.length * B.length := by
  induction A with
  | nil => simp [rectangle]
  | cons u A ih =>
    change ((B.map fun v => u ++ v) ++ rectangle A B).length = (A.length+1)*B.length
    rw [List.length_append, List.length_map, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem code_rectangle {A B : Language} {d e m n : Nat}
    (ha : Code A d m) (hb : Code B e n) : Code (rectangle A B) (d+e) (m*n) := by
  constructor
  · intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_rectangle.mp hw
    simp [ha.width u hu, hb.width v hv]
  · simp [length_rectangle, ha.count, hb.count]
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro u _
      apply List.pairwise_map.mpr
      exact hb.separate.imp fun h => far_right u u rfl h
    · apply ha.separate.imp
      intro u v h s hs t ht
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ht
      exact far_left x y h

theorem cross_rectangle {A B X Y : Language} {d : Nat}
    (h : Cross A X ∨ ((∀ u ∈ A, u.length = d) ∧ (∀ x ∈ X, x.length = d) ∧ Cross B Y)) :
    Cross (rectangle A B) (rectangle X Y) := by
  intro s hs t ht
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_rectangle.mp hs
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_rectangle.mp ht
  rcases h with h | ⟨ha, hX, hb⟩
  · exact far_left v y (h u hu x hx)
  · exact far_right u x ((ha u hu).trans (hX x hx).symm) (hb v hv y hy)

theorem code_union {α : Type} (s : List α) (f : α → Language) (size : α → Nat) (d : Nat)
    (hs : ∀ i ∈ s, Code (f i) d (size i))
    (hc : s.Pairwise (fun i j => Cross (f i) (f j))) :
    Code (s.flatMap f) d ((s.map size).sum) := by
  constructor
  · intro w hw
    obtain ⟨i, hi, hwi⟩ := List.mem_flatMap.mp hw
    exact (hs i hi).width w hwi
  · rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact (hs i hi).count
  · exact List.pairwise_flatMap.mpr ⟨fun i hi => (hs i hi).separate, hc⟩

/-- Independent repetition gives a code at every positive multiple of the block length. -/
theorem Code.powers {A : Language} {d n : Nat} (h : Code A d n) (k : Nat) :
    ∃ B, Code B (d*k) (n^k) := by
  induction k with
  | zero =>
    refine ⟨[[]], ?_⟩
    constructor <;> simp
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    exact ⟨rectangle B A, by simpa [Nat.mul_succ, Nat.pow_succ] using code_rectangle hB h⟩

end C7
