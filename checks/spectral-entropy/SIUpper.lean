import SIBase

/-! # Exponential moments for nonnegative one-site tests
The exterior domination hypothesis can be used repeatedly under the
same reference law. Null exterior fibres contribute zero. -/
noncomputable section
namespace SpectralEntropy
open EntropyBridge Finset
variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
  {π : Ω → ℝ} {v : ι → Ω → X} {S : Finset ι} {K : ℝ}

def Dominated (v : ι → Ω → X) (S : Finset ι) (π : Ω → ℝ) (K : ℝ) : Prop :=
  ∀ i ∈ S, ∀ a z, marginal (v i) (given (outside v {i}) π z) a ≤ K * marginal (v i) π a

/-- Transfer the exterior probability bound to a nonnegative test multiplied
by an arbitrary nonnegative function of the exterior. -/
lemma exterior_test (hp : ∀ x, 0 ≤ π x) (hd : Dominated v S π K)
    (i : ι) (hi : i ∈ S) (f : X → ℝ) (hf : ∀ a, 0 ≤ f a)
    (R : (ι → Option X) → ℝ) (hR : ∀ z, 0 ≤ R z) :
    (∑ x, π x * f (v i x) * R (outside v {i} x)) ≤
      (K * ∑ a, marginal (v i) π a * f a) * (∑ x, π x * R (outside v {i} x)) := by
  let e := outside v {i}
  have haux (z) :
      (∑ x with e x = z, π x * f (v i x)) ≤
       (K * ∑ a, marginal (v i) π a * f a) * marginal e π z := by
    have hh : 0 ≤ marginal e π z := sum_nonneg fun x _ => hp x
    rcases hh.eq_or_lt with h|h
    · rw [← h, mul_zero]
      apply le_of_eq
      refine sum_eq_zero fun x hx => ?_
      have hx' : π x ≤ marginal e π z := single_le_sum (fun y _ => hp y) hx
      rw [le_antisymm (hx'.trans h.ge) (hp x), zero_mul]
    apply (div_le_iff₀ h).mp
    have ht : (∑ a, marginal (v i) (given e π z) a * f a) ≤
        K * ∑ a, marginal (v i) π a * f a := by
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd i hi a z) (hf a)
    rw [marginal_test] at ht
    rw [div_eq_mul_inv, sum_mul]
    refine le_trans (le_of_eq ?_) ht
    simp only [given, sum_filter, ite_mul, zero_mul, div_eq_mul_inv]
    exact sum_congr rfl fun x _ => by split <;> ring
  rw [← sum_fiberwise univ e (fun x => π x * f (v i x) * R (e x)),
      ← marginal_test e π R, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (haux z) (hR z))
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem upper_mgf (hp : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1)
    (hd : Dominated v S π K) : UpperMGF v S π K := by
  intro g hg
  let b := fun i => ∑ a, marginal (v i) π a * (Real.exp (g i a) - 1)
  let M := fun U => ∑ x, π x * Real.exp (obs v U g x)
  have hM (U) : 0 < M U := by
    have hs : ∃ x, 0 < π x := by
      by_contra! h
      have := sum_nonpos (s := univ) fun x _ => h x
      linarith
    obtain ⟨x,hx⟩ := hs
    exact lt_of_lt_of_le (mul_pos hx (Real.exp_pos _))
      (single_le_sum (f := fun y => π y * Real.exp (obs v U g y))
        (fun y _ => mul_nonneg (hp y) (Real.exp_pos _).le) (mem_univ x))
  suffices h : ∀ U ⊆ S, M U ≤ Real.exp (K * ∑ i ∈ U, b i) from
    (Real.log_le_iff_le_exp (hM S)).mpr (h S (Subset.refl _))
  intro U
  induction U using Finset.induction_on with
  | empty => intro; simp [M,obs,hn]
  | @insert i U hi ih =>
    intro hsub
    obtain ⟨hiS,hU⟩ := insert_subset_iff.mp hsub
    let R := fun z : ι → Option X =>
      Real.exp (∑ j ∈ U, (z j).elim (0 : ℝ) (g j))
    have hr (x : Ω) : R (outside v {i} x) = Real.exp (obs v U g x) := by
      unfold R obs
      congr 1
      apply sum_congr rfl
      intro j hj
      simp [outside, ne_of_mem_of_not_mem hj hi]
    have ht := exterior_test hp hd i hiS (fun a => Real.exp (g i a) - 1)
      (fun a => sub_nonneg.mpr (Real.one_le_exp (hg i hiS a))) R (fun _ => (Real.exp_pos _).le)
    simp only [hr] at ht
    have hs : M (insert i U) - M U ≤ (K * b i) * M U := by
      refine le_trans (le_of_eq ?_) ht
      unfold M
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [obs, sum_insert hi, Real.exp_add]
      unfold obs
      ring
    rw [sum_insert hi, mul_add, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hU) (Real.exp_pos _).le)
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (K * b i)) (hM U).le
    linarith

end SpectralEntropy
