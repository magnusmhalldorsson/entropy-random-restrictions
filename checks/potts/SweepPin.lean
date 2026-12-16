import Sharp
import SweepGlobal
/-! # Moving between averaged costs and individual pinnings
The chain rule turns the sum of the two marginal entropies under a pin
into the inequality used to control a single exterior cost after a refresh. -/
noncomputable section
open Finset EntropyBridge
namespace Sweep
variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
  {U : Finset V} {ε L a b C : ℝ} {m : ℕ} {z : V → ℝ} {B : Finset (Finset V)}
variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    {v : V → Ω → X} {μ ρ : Ω → ℝ}

lemma pinned {π : Ω → ℝ} (hμ : ∀ x, 0 < μ x) (hb : All v μ C)
    (pin : Global.Pin v μ U π) : Global.AT v U π C := by
  intro ρ h hr
  have hm : Supported ρ μ := ⟨h.left,fun i => (hμ i).le,fun i _ => hμ i⟩
  obtain ⟨y,hy,rfl⟩ := pin
  let f := outside v U
  have hz (x) (hx : f x ≠ y) : ρ x = 0 := by
    apply le_antisymm _ (h.left x)
    by_contra! hn
    have hh := h.support x hn
    simp [given,show outside v U x ≠ y from hx] at hh
  have h1 : marginal f ρ y = 1 := by
    rw [← hr]
    exact sum_subset (filter_subset _ _) (fun i hi hni =>
      hz i (fun he => hni (mem_filter.mpr ⟨hi,he⟩)))
  have h2 (z) (hne : z ≠ y) : marginal f ρ z = 0 :=
    sum_eq_zero fun i hi => hz i ((mem_filter.mp hi).2 ▸ hne)
  have h3 : given f ρ y = ρ := by
    funext i
    by_cases hi : f i = y
    · simp [given,hi,h1]
    · simp [given,hi,hz i hi]
  have h4 : residual v ρ μ U = kl ρ (given f μ y) := by
    rw [show residual v ρ μ U = _ from kl_conditional hm f,sum_eq_single y]
    · rw [h1,h3,one_mul]
    · intro z _ hne; rw [h2 _ hne,zero_mul]
    · simp
  have h5 (j) (hj : j ∈ U) :
      residual v ρ μ {j} = residual v ρ (given f μ y) {j} := by
    rw [← Global.average_residual hm v (singleton_subset_iff.mpr hj),sum_eq_single y]
    · change marginal f ρ y * residual v (given f ρ y) _ _ = _
      rw [h1,h3,one_mul]
    · intro z _ hne; rw [show marginal (outside v U) ρ z = 0 from h2 _ hne,zero_mul]
    · simp
  have hu := hb U ρ hm
  rw [h4] at hu
  unfold Global.cost
  rw [mul_sum]
  exact hu.trans (sum_le_sum fun j hj => le_of_eq (congrArg (C * ·) (h5 j hj)))

lemma spill {F : Finset V} {i : V} {d : ℝ} (hi : i ∉ F)
    (hd : 0 ≤ d) (hsmall : d ≤ 1/32)
    (test : ∀ π, Global.Pin v μ (insert i F) π → ∀ τ, Supported τ π → (∑ x, τ x = 1) →
      kl (marginal (v i) τ) (marginal (v i) π) +
      kl (marginal (outside v {i}) τ) (marginal (outside v {i}) π)
        ≤ (1+4*(4*d))*kl τ π)
    (h : Supported ρ μ) :
    residual v (Global.liftLaw v ρ μ F) μ {i} ≤
      residual v ρ μ {i} + 32*d*(residual v ρ μ F + residual v ρ μ {i}) := by
  let U := insert i F
  let f := outside v U
  let g := outside v {i}
  have he : U.erase i = F := erase_insert hi
  have hh := residual_drop h v U i
  rw [he] at hh
  have h1 : residual v ρ μ U - residual v ρ μ F +
      (residual v ρ μ U - residual v ρ μ {i}) ≤ (1+4*(4*d))*residual v ρ μ U := by
    rw [hh]
    conv_lhs =>
      rhs
      rw [← Global.average_residual h v (show {i} ⊆ U from singleton_subset_iff.mpr (mem_insert_self _ _))]
    rw [show residual v ρ μ U = _ from kl_conditional h f,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sub, ← mul_add,mul_left_comm]
    rcases ((h.map f).left y).eq_or_lt with h0|h0
    · change marginal f ρ y * _ ≤ _
      rw [← h0,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ h0.le
    have H := test _ ⟨y,(h.map f).support y h0,rfl⟩ _ (h.given f y) (given_sum _ _ h0)
    have hq := kl_chain (h.given f y) g
    change kl _ _ + (kl (given f ρ y) (given f μ y) -
      kl (given f ρ y) (refresh g (given f ρ y) (given f μ y))) ≤ _
    rw [show kl (given f ρ y) (given f μ y) - kl (given f ρ y)
      (refresh g (given f ρ y) (given f μ y)) =
        kl (marginal g (given f ρ y)) (marginal g (given f μ y)) by linarith only [hq]]
    exact H
  have h2 : residual v ρ μ U ≤ 2*(residual v ρ μ F + residual v ρ μ {i}) := by
    nlinarith only [h1,mul_le_mul_of_nonneg_right hsmall (Global.residual_nonneg h v U)]
  refine (Global.lift_exceptional h v F i).trans ?_
  unfold U at *
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hd]
end Sweep
