module
public import C7.Certificate
public import ShannonBounds.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-! Identify the certified word code with an independent set in Mathlib's
cycle graph, using the strong power and capacity from Buys–Polak–Zuiddam. -/
namespace C7
open SimpleGraph ShannonBounds

private def atPos (u : Word) (j : Nat) : Fin 7 := u[j]?.getD 0

private theorem far_coordinate {u v : Word} (h : wordFar u v = true) :
    ∃ j, j < u.length ∧ j < v.length ∧ symbolFar (atPos u j) (atPos v j) = true := by
  induction u generalizing v with
  | nil => cases v <;> simp [wordFar] at h
  | cons x u ih =>
    cases v with
    | nil => simp [wordFar] at h
    | cons y v =>
      rcases Bool.or_eq_true_iff.mp h with head | tail
      · exact ⟨0, by simp, by simp, by simpa [atPos] using head⟩
      · obtain ⟨j, hu, hv, far⟩ := ih tail
        exact ⟨j+1, Nat.succ_lt_succ hu, Nat.succ_lt_succ hv, by simpa [atPos] using far⟩

private theorem cycle_far : ∀ x y : Fin 7, symbolFar x y = true →
    x ≠ y ∧ ¬(cycleGraph 7).Adj x y := by decide

theorem Code.le_indepNum {A : Language} {d n : Nat} (h : Code A d n) :
    n ≤ (strongPower (cycleGraph 7) d).indepNum := by
  classical
  let f (i : Fin A.length) (k : Fin d) := atPos A[i] k.val
  have sep {i j : Fin A.length} (hne : i ≠ j) :
      ∃ k : Fin d, f i k ≠ f j k ∧ ¬(cycleGraph 7).Adj (f i k) (f j k) := by
    have hw : wordFar A[i] A[j] = true := by
      rcases lt_or_gt_of_ne hne with lt | gt
      · exact h.separate.rel_getElem_of_lt i.isLt j.isLt lt
      · rw [wordFar_swap]
        exact h.separate.rel_getElem_of_lt j.isLt i.isLt gt
    obtain ⟨k, hki, _, hk⟩ := far_coordinate hw
    have len : A[i].length = d := h.width _ (List.get_mem A i)
    rw [len] at hki
    exact ⟨⟨k,hki⟩, cycle_far _ _ hk⟩
  have inj : Function.Injective f := by
    intro i j heq
    by_contra ne
    obtain ⟨k, diff, _⟩ := sep ne
    exact diff (congrFun heq k)
  let S := Finset.univ.image f
  have indep : (strongPower (cycleGraph 7) d).IsIndepSet (S : Set (Fin d → Fin 7)) := by
    apply (SimpleGraph.isIndepSet_iff _).2
    intro x hx y hy hxy adj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, diff, noEdge⟩ := sep (fun e => hxy (congrArg f e))
    exact (adj.2 k).elim diff noEdge
  have card : S.card = n := by
    simp [S, Finset.card_image_of_injective _ inj, h.count]
  simpa only [← card] using SimpleGraph.IsIndepSet.card_le_indepNum (t := S) indep

theorem alpha_680 : Certificate.M ≤ (strongPower (cycleGraph 7) 680).indepNum :=
  Certificate.block_code.elim fun _ h => h.le_indepNum

theorem capacity_ge_root :
    (Certificate.M : ℝ) ^ ((1 : ℝ)/680) ≤ shannonCapacity (cycleGraph 7) := by
  calc (Certificate.M : ℝ) ^ ((1 : ℝ)/680)
      ≤ (((strongPower (cycleGraph 7) 680).indepNum : ℕ) : ℝ) ^ ((1 : ℝ)/680) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_680
    _ ≤ _ := shannonCapacity_ge_root _ 680 (by decide)

set_option maxRecDepth 40000 in
set_option exponentiation.threshold 12000 in
/-- The strict decimal lower bound on the real-valued Shannon capacity. -/
theorem capacity_gt_decimal : (3.258838710861247 : ℝ) < shannonCapacity (cycleGraph 7) := by
  apply lt_of_lt_of_le _ capacity_ge_root
  rw [show (3.258838710861247 : ℝ) = (3258838710861247 : ℝ)/1000000000000000 by norm_num,
    one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity)]
  change ((3258838710861247 : ℝ)/1000000000000000)^((680 : ℕ) : ℝ) < (Certificate.M : ℝ)
  rw [Real.rpow_natCast, div_pow, div_lt_iff₀ (by positivity)]
  have h : 3258838710861247^680 < Certificate.M * 1000000000000000^680 := by
    rw [show (1000000000000000 : ℕ) = 10^15 by decide, ← Nat.pow_mul]
    exact Certificate.rate_interval.1
  exact_mod_cast h

end C7
