import LiveEntropy
import LiveNonempty
import Global

/-!
# Normalising non-negative functions under a strictly positive reference

The weighted functional tests and KL tests are equivalent on the finite
positive laws in the mutual-choice problem. The zero function is allowed.
-/
noncomputable section
namespace Live
open Finset EntropyBridge PairProjection Real Function
variable {Ω V A : Type} [Fintype Ω] [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A]

theorem phi_mul (m t : ℝ) : phi (m * t) = m * phi t + phi m * t := by
  by_cases hm : m = 0
  · simp [hm,phi]
  by_cases ht : t = 0
  · simp [ht,phi]
  unfold phi
  rw [Real.log_mul hm ht]
  ring

theorem scale_ent (μ f : Ω → ℝ) (m : ℝ) :
    ent μ (fun z => m * f z) = m * ent μ f := by
  have he : (∑ z, μ z * (m * f z)) = m * ∑ z, μ z * f z := by
    simp only [mul_left_comm (μ _) m, ← mul_sum]
  unfold ent
  rw [he]
  simp only [phi_mul,mul_add,sum_add_distrib,mul_left_comm (μ _) m,
    mul_left_comm (μ _) (phi m),← mul_sum]
  ring

omit [Fintype A] in
theorem scale_cond (μ f : Ω → ℝ) (g : Ω → A) (m : ℝ) :
    cond μ g (fun z => m * f z) = fun z => m * cond μ g f z := by
  funext z
  simp only [cond,marginal,mul_left_comm (μ _) m,← mul_sum,mul_div_assoc]

theorem cond_total (μ f : Ω → ℝ) (hp : ∀ z, 0 < μ z) (g : Ω → A) :
    ∑ z, μ z * cond μ g f z = ∑ z, μ z * f z := by
  let w := fun z => μ z * f z
  let d := fun a => marginal g w a / marginal g μ a
  change (∑ z, μ z * d (g z)) = ∑ z, w z
  rw [← marginal_test g μ d,← marginal_sum g w]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : ∃ z, g z = a
  · obtain ⟨z,rfl⟩ := h
    exact mul_div_cancel₀ _ (ne_of_gt (sum_pos (fun z _ => hp z)
      ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
  · push_neg at h
    simp [marginal,h]

theorem normalize_test (μ f : Ω → ℝ) (hp : ∀ z, 0 < μ z) (hn : ∑ z, μ z = 1)
    (hf : ∀ z, 0 ≤ f z) : ∃ (m : ℝ) (ρ : Ω → ℝ), 0 ≤ m ∧ Supported ρ μ ∧
      (∑ z, ρ z = 1) ∧ f = fun z => m * (ρ z / μ z) := by
  let m := ∑ z, μ z * f z
  have hm : 0 ≤ m := sum_nonneg fun z _ => mul_nonneg (hp z).le (hf z)
  rcases hm.eq_or_lt with hz | h
  · refine ⟨0, μ,le_rfl,⟨fun z => (hp z).le,fun z => (hp z).le,fun z _ => hp z⟩,hn,?_⟩
    have hz' := (sum_eq_zero_iff_of_nonneg (fun z _ => mul_nonneg (hp z).le (hf z))).mp hz.symm
    funext z
    simp only [zero_mul]
    exact (mul_eq_zero.mp (hz' z (mem_univ _))).resolve_left (hp z).ne'
  · refine ⟨m,fun z => μ z * f z / m,h.le,⟨fun z => div_nonneg
      (mul_nonneg (hp z).le (hf z)) h.le,fun z => (hp z).le,fun z _ => hp z⟩,?_,?_⟩
    · simp only [div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ h.ne'
    · funext z
      have hmz := hp z
      field_simp

omit [DecidableEq V] in
theorem ei_iff {μ : Ω → ℝ} (hp : ∀ z, 0 < μ z) (hn : ∑ z, μ z = 1)
    (v : V → Ω → A) (r : V → ℝ) : EI μ v r ↔ Projection μ v r := by
  refine ⟨fun h => h.projection,?_⟩
  intro h f hf
  obtain ⟨m,ρ,hm,hp',hn',rfl⟩ := normalize_test μ f hp hn hf
  simp only [scale_cond,scale_ent,ent_ratio hp' hn',ent_cond hp' hn',
    mul_left_comm (r _) m,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h ρ hp' hn') hm

theorem weighted_iff {μ : (V → A) → ℝ} (hp : ∀ z, 0 < μ z) (hn : ∑ z, μ z = 1)
    (a : A) (C : V → ℝ) : WeightedAT μ a C ↔ Terminal.Weighted μ a C := by
  refine ⟨fun h => h.terminal,?_⟩
  intro h f hf
  have hd (g : (V → A) → (V → A)) :
      (∑ z, μ z * (phi (f z) - phi (cond μ g f z))) =
      ent μ f - ent μ (cond μ g f) := by
    simp only [mul_sub,sum_sub_distrib,ent,cond_total μ f hp g]
    ring
  simp_rw [hd]
  obtain ⟨m,ρ,hm,hp',hn',rfl⟩ := normalize_test μ f hp hn hf
  simp only [scale_cond,scale_ent,ent_ratio hp' hn',ent_cond hp' hn',← mul_sub,
    mul_left_comm (C _) m,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  refine (h ρ hp' hn').trans_eq (sum_congr rfl ?_)
  intro i _
  rw [kl_chain hp' (fun x => update x i a),add_sub_cancel_left]

theorem weighted_of_global {μ : (V → A) → ℝ} (hp : ∀ z, 0 < μ z) (hn : ∑ z, μ z = 1)
    (a : A) {C : ℝ} (hat : Global.AT (fun i (x : V → A) => x i) univ μ C) :
    WeightedAT μ a (fun _ => C) := by
  apply (weighted_iff hp hn _ _).mpr
  intro ρ h hρ
  simp_rw [← exterior_loss h,← mul_sum]
  exact hat ρ h hρ

end Live
