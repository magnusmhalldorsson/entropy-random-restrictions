import LocalComparison
import EntropyBridge

/-! Data processing for the contribution of a single target symbol. -/

noncomputable section
namespace Symbol
open EntropyBridge LocalComparison

variable {Ω I A J : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
  [DecidableEq A] [Fintype J] [DecidableEq J] {ρ τ π : Ω → ℝ}

omit [Fintype Ω] in
/-- The log-sum inequality for unnormalised masses on any finite event. -/
theorem log_sum (h : Supported ρ τ) (s : Finset Ω) :
    cost (∑ x ∈ s, ρ x) (∑ x ∈ s, τ x) ≤ ∑ x ∈ s, cost (ρ x) (τ x) := by
  have hr : 0 ≤ ∑ x ∈ s, ρ x := Finset.sum_nonneg fun x _ => h.left x
  rcases hr.eq_or_lt with hz | hp
  · have h0 (x : Ω) (hx : x ∈ s) : ρ x = 0 :=
      le_antisymm ((Finset.single_le_sum (fun y _ => h.left y) hx).trans_eq hz.symm)
        (h.left x)
    rw [← hz]
    simp only [cost, zero_mul, sub_zero, zero_add]
    exact le_of_eq (Finset.sum_congr rfl fun x hx => by simp [h0 x hx])
  have ht' : 0 < ∑ x ∈ s, τ x := by
    by_contra! hn
    apply (not_le.mpr hp)
    apply Finset.sum_nonpos
    intro x hx
    by_contra! hx'
    exact (not_lt.mpr hn) ((h.support x hx').trans_le
      (Finset.single_le_sum (fun y _ => h.right y) hx))
  let z := Real.log ((∑ x ∈ s, ρ x) / ∑ x ∈ s, τ x)
  have hh (x : Ω) : ρ x * z - τ x * (Real.exp z - 1) ≤ cost (ρ x) (τ x) := by
    rcases (h.right x).eq_or_lt with h0 | hpos
    · have hρ : ρ x = 0 := le_antisymm
        (not_lt.mp (fun hx => (h.support x hx).ne h0)) (h.left x)
      simp [cost, hρ, ← h0]
    · exact sub_le_iff_le_add.mpr (dual (h.left x) hpos z)
  have hh' := Finset.sum_le_sum (s := s) fun x _ => hh x
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hh'
  unfold z at hh'
  rw [Real.exp_log (div_pos hp ht'), mul_sub, mul_div_cancel₀ _ ht'.ne', mul_one] at hh'
  unfold cost
  unfold cost at hh'
  linarith only [hh']

/-- The two laws agree on the initially pinned variables. Their remaining
conditional marginals are compared at one specified output a. -/
theorem data_processing (h : Supported ρ τ) (f : Ω → I) (g : Ω → A)
    (hf : marginal f ρ = marginal f τ) (a : A) :
    (∑ i, marginal f ρ i * cost (marginal g (given f ρ i) a)
      (marginal g (given f τ i) a)) ≤
      ∑ x with g x = a, cost (ρ x) (τ x) := by
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun x => g x = a) f
    (fun x => cost (ρ x) (τ x))]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases ((h.map f).left i).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    apply Finset.sum_nonneg
    intro x _
    rcases (h.right x).eq_or_lt with he | ht
    · have hρ : ρ x = 0 := le_antisymm
        (not_lt.mp (fun hx => (h.support x hx).ne he)) (h.left x)
      simp [cost, hρ, ← he]
    · exact (sq_nonneg _).trans (hell_le (h.left x) ht)
  rw [marginal_given, marginal_given, ← hf]
  have hs : (Finset.univ.filter fun x => (f x, g x) = (i, a)) =
      ((Finset.univ.filter fun x => g x = a).filter fun x => f x = i) := by
    ext x
    simp [and_comm]
  apply le_trans _ (log_sum h _)
  rw [← hs]
  change marginal f ρ i * cost (_ / marginal f ρ i) (_ / marginal f ρ i) ≤
    cost (marginal (fun x => (f x, g x)) ρ (i, a))
      (marginal (fun x => (f x, g x)) τ (i, a))
  unfold cost
  rw [div_div_div_cancel_right₀ hp.ne', mul_add, mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']

/-- The updated law preserves every observation of the exterior. -/
theorem refresh_data_processing (h : Supported ρ π) (j : Ω → J) (k : J → I)
    (g : Ω → A) (a : A) :
    (∑ i, marginal (k ∘ j) ρ i * cost (marginal g (given (k ∘ j) ρ i) a)
      (marginal g (given (k ∘ j) (refresh j ρ π) i) a)) ≤
      ∑ x with g x = a, cost (ρ x) (refresh j ρ π x) := by
  apply data_processing (h.refresh_right j)
  rw [← marginal_comp, ← marginal_comp, marginal_refresh h j]

end Symbol
