module
public import C7.Channel

@[expose] public section

/-! A sound checker for finite unions of rectangular zero-error codes.
No grammar row or asserted separation is an assumption of the soundness theorem. -/
namespace C7.Circuit
open C7

abbrev Edge := Nat × Nat

def mark : List Nat → Nat
  | [] => 0
  | j :: s => (2 ^ j) ||| mark s

theorem marked {s : List Nat} {j : Nat} (h : (mark s).testBit j = true) : j ∈ s := by
  induction s with
  | nil => simp [mark] at h
  | cons x s ih =>
    simp only [mark, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

structure Row where
  width : Nat
  count : Nat
  edges : List Edge
  peers : List Nat
  bits : Nat
  bits_eq : bits = mark peers

def row (d n : Nat) (es : List Edge) (ps : List Nat) : Row :=
  ⟨d, n, es, ps, mark ps, rfl⟩

abbrev Table := Nat → Row

def literal (i : Nat) : Word :=
  if i = 0 then [] else [⟨(i-1)%7, Nat.mod_lt _ (by decide)⟩]

def family (t : Table) (i : Nat) : Language :=
  if i < 8 then [literal i] else
    (t i).edges.flatMap fun (a,b) =>
      if _ : a < i ∧ b < i then rectangle (family t a) (family t b) else []
termination_by i
decreasing_by all_goals omega

def rect (t : Table) (p : Edge) : Language :=
  rectangle (family t p.1) (family t p.2)

def earlier (t : Table) (i : Nat) : Bool :=
  (t i).edges.all fun p => decide (p.1 < i ∧ p.2 < i)

theorem ends_lt {t : Table} {i : Nat} (h : earlier t i = true)
    {p : Edge} (hp : p ∈ (t i).edges) : p.1 < i ∧ p.2 < i :=
  of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem family_leaf (t : Table) {i : Nat} (h : i < 8) : family t i = [literal i] := by
  rw [family, ite_eq_left h]

theorem family_inner (t : Table) {i : Nat} (h : ¬i < 8) (he : earlier t i = true) :
    family t i = (t i).edges.flatMap (rect t) := by
  rw [family, ite_eq_right h]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  rintro ⟨a,b⟩ hp
  exact dite_eq_left (ends_lt he hp)

/-- Peer lists are oriented by node index. Either order is accepted at a use. -/
def known (t : Table) (i j : Nat) : Bool :=
  if i < j then (t j).bits.testBit i else (t i).bits.testBit j

def branchFar (t : Table) (p q : Edge) : Bool :=
  known t p.1 q.1 || (decide ((t p.1).width = (t q.1).width) && known t p.2 q.2)

def eachPair {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (f x) && eachPair f xs

theorem pairs_sound {α : Type} {f : α → α → Bool} {s : List α}
    (h : eachPair f s = true) : s.Pairwise (fun x y => f x y = true) := by
  induction s with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (List.all_eq_true.mp hh) (ih ht)

def area (t : Table) (p : Edge) := (t p.1).count * (t p.2).count

def shape (t : Table) (i : Nat) : Bool :=
  let r := t i
  if i < 8 then decide (r.width = (literal i).length ∧ r.count = 1) else
    r.edges.all (fun p => decide ((t p.1).width + (t p.2).width = r.width)) &&
    decide ((r.edges.map (area t)).sum = r.count) &&
    eachPair (branchFar t) r.edges

def peerOK (t : Table) (i j : Nat) : Bool :=
  decide (j < i) &&
    (if i < 8 then wordFar (literal i) (literal j) else
      decide (8 ≤ j) &&
      (t i).edges.all fun p => (t j).edges.all fun q => branchFar t p q)

def check (t : Table) (n : Nat) : Bool :=
  (List.range n).all fun i => earlier t i && shape t i && (t i).peers.all (peerOK t i)

def Good (t : Table) (i : Nat) : Prop :=
  Code (family t i) (t i).width (t i).count ∧
    ∀ j ∈ (t i).peers, Cross (family t i) (family t j)

private theorem known_sound {t : Table} {i j : Nat} (hi : Good t i) (hj : Good t j)
    (h : known t i j = true) : Cross (family t i) (family t j) := by
  unfold known at h
  split at h
  · rw [(t j).bits_eq] at h
    exact (hj.2 i (marked h)).swap
  · rw [(t i).bits_eq] at h
    exact hi.2 j (marked h)

private theorem branch_sound {t : Table} {p q : Edge}
    (pa : Good t p.1) (pb : Good t p.2) (qa : Good t q.1) (qb : Good t q.2)
    (h : branchFar t p q = true) : Cross (rect t p) (rect t q) := by
  apply cross_rectangle (d := (t p.1).width)
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl (known_sound pa qa h)
  · obtain ⟨eq, hx⟩ := Bool.and_eq_true_iff.mp h
    have widths : (t p.1).width = (t q.1).width := of_decide_eq_true eq
    exact .inr ⟨pa.1.width, fun u hu => (qa.1.width u hu).trans widths.symm, known_sound pb qb hx⟩

/-- Every accepted row denotes a code of the advertised length and cardinality.
The second conclusion certifies each advertised cross-family separation. -/
theorem check_sound {t : Table} {n : Nat} (pass : check t n = true) :
    ∀ i < n, Good t i := by
  have checks (i : Nat) (hi : i < n) :
      (earlier t i = true ∧ shape t i = true) ∧ (t i).peers.all (peerOK t i) = true := by
    have h := List.all_eq_true.mp pass i (List.mem_range.mpr hi)
    simpa only [Bool.and_eq_true] using h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨⟨he, hs⟩, hp⟩ := checks i hi
    have before {j : Nat} (hj : j < i) := ih j hj (Nat.lt_trans hj hi)
    have child {p : Edge} (h : p ∈ (t i).edges) : Good t p.1 ∧ Good t p.2 :=
      ⟨before (ends_lt he h).1, before (ends_lt he h).2⟩
    constructor
    · by_cases leaf : i < 8
      · have sh : (t i).width = (literal i).length ∧ (t i).count = 1 := by
          simpa only [shape, ite_eq_left leaf, decide_eq_true_eq] using hs
        rw [family_leaf t leaf, sh.1, sh.2]
        constructor <;> simp_all
      · simp only [shape, ite_eq_right leaf, Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨widths, count⟩, sep⟩ := hs
        rw [family_inner t leaf he, ← count]
        apply code_union
        · intro p h
          have width := of_decide_eq_true (List.all_eq_true.mp widths p h)
          rw [← width]
          exact code_rectangle (child h).1.1 (child h).2.1
        · apply (pairs_sound sep).imp_of_mem
          intro p q h₁ h₂ rel
          exact branch_sound (child h₁).1 (child h₁).2 (child h₂).1 (child h₂).2 rel
    · intro j hj
      have valid := List.all_eq_true.mp hp j hj
      simp only [peerOK, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨lt, pair⟩ := valid
      by_cases leaf : i < 8
      · rw [family_leaf t leaf, family_leaf t (Nat.lt_trans lt leaf)]
        simpa [Cross] using (show wordFar (literal i) (literal j) = true from by simpa [leaf] using pair)
      · simp only [ite_eq_right leaf, Bool.and_eq_true, decide_eq_true_eq] at pair
        obtain ⟨inner, entries⟩ := pair
        have ej := (checks j (Nat.lt_trans lt hi)).1.1
        rw [family_inner t leaf he, family_inner t (Nat.not_lt.mpr inner) ej]
        intro u hu v hv
        obtain ⟨p, h₁, hu⟩ := List.mem_flatMap.mp hu
        obtain ⟨q, h₂, hv⟩ := List.mem_flatMap.mp hv
        have qlt := ends_lt ej h₂
        have rel := List.all_eq_true.mp (List.all_eq_true.mp entries p h₁) q h₂
        exact branch_sound (child h₁).1 (child h₁).2 (before (Nat.lt_trans qlt.1 lt))
          (before (Nat.lt_trans qlt.2 lt)) rel u hu v hv

end C7.Circuit
