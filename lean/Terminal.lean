import PairProjection
import ChoiceLaw

/-! A terminal lower bound from a competitor conditioned on one coordinate. -/
noncomputable section
namespace Terminal

open EntropyBridge PairProjection Finset

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Replacing the observed coordinate by a fixed placeholder records its exterior. -/
def Weighted (μ : (V → A) → ℝ) (a : A) (C : V → ℝ) : Prop :=
  ∀ ρ, Supported ρ μ → ∑ x, ρ x = 1 →
    kl ρ μ ≤ ∑ i, C i * kl ρ (refresh (fun y => Function.update y i a) ρ μ)

/-- Valid weighted tensorisation requires every coefficient to be at least one. -/
theorem coefficient_unit [Nonempty A] (M : ChoiceLaw.Model V A) {R : ℝ}
    (hR : 1 ≤ R) (hA : 1 < Fintype.card A) (a : A) (C : V → ℝ)
    (hc : ∀ i, 0 ≤ C i) (hat : Weighted (M.prob R) a C) (i : V) : 1 ≤ C i := by
  let μ := M.prob R
  let s : Finset (V → A) := univ.filter (fun x => x i = a)
  let ρ := conditional μ s
  let v := fun x : V → A => x i
  let g := fun j (x : V → A) => Function.update x j a
  have hp (x : V → A) : 0 < μ x := div_pos (Real.exp_pos _) (M.Z_pos R)
  have h1 : ∑ x, μ x = 1 := (M.law R hR).total
  have hs : 0 < mass μ s :=
    sum_pos (fun x _ => hp x) ⟨fun _ => a, by simp [s]⟩
  have ht : mass μ s < 1 := by
    haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hA
    obtain ⟨b, hb⟩ := exists_ne a
    unfold mass s
    rw [sum_filter, ← h1]
    apply sum_lt_sum
    · intro x _
      split
      · exact le_rfl
      · exact (hp x).le
    · exact ⟨fun _ => b, mem_univ _, by simp only [if_neg hb]; exact hp _⟩
  have h : Supported ρ μ := conditional_supported (fun x => (hp x).le) hs
  have hm : ∑ x, ρ x = 1 := conditional_sum hs
  have hk : kl ρ μ = -Real.log (mass μ s) := conditional_cost hs
  have hpos : 0 < kl ρ μ := hk.symm ▸ neg_pos.mpr (Real.log_neg hs ht)
  have hv : marginal v ρ = Mixing.point a :=
    forced hs (fun x hx => (mem_filter.mp hx).2)
  have hfull : kl (marginal v ρ) (marginal v μ) = kl ρ μ := by
    rw [hv, Mixing.point_kl, hk]
    rfl
  have he (j : V) (hj : j ≠ i) : kl ρ (refresh (g j) ρ μ) ≤ 0 := by
    have heq : v ∘ g j = v := by
      funext x
      simp [v, g, Ne.symm hj]
    have hle := kl_marginal_le (h.map (g j)) v
    rw [marginal_comp, marginal_comp, heq, hfull] at hle
    linarith only [hle, kl_chain h (g j)]
  have hi : kl ρ (refresh (g i) ρ μ) ≤ kl ρ μ := by
    have hn := kl_nonneg (h.map (g i)) (by rw [marginal_sum, marginal_sum, hm, h1])
    linarith only [hn, kl_chain h (g i)]
  apply le_of_mul_le_mul_right _ hpos
  rw [one_mul]
  apply (hat ρ h hm).trans
  calc
    _ ≤ ∑ j : V, if j = i then C i * kl ρ μ else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst j
        rw [if_pos rfl]
        exact mul_le_mul_of_nonneg_left hi (hc i)
      · rw [if_neg hj]
        exact mul_nonpos_of_nonneg_of_nonpos (hc j) (he j hj)
    _ = _ := by simp

end Terminal
