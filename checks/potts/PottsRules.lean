import SweepPin
import PairKL

/-! # Weighted Potts laws satisfy the block refresh estimates -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

open Sweep

def localCost (δ η : ℝ) (m : ℕ) :=
  1 + (m:ℝ)*(2+(amplification δ η)^2*(2/(1-pairRate δ η))^(m-1))

lemma localCost_ge (hd : 0 < δ) (he : 0 < η) (m : ℕ) :
    1 ≤ localCost δ η m := by
  have hr := sub_pos.mpr (pairRate_lt hd he)
  unfold localCost
  exact le_add_of_nonneg_right (by positivity)

lemma small (F : Finset V) {m : ℕ} (hf : F.card ≤ m) :
    Bound M.site M.law F (fun _ => localCost δ η m) := by
  intro ρ h
  rcases F.eq_empty_or_nonempty with rfl | hF
  · rw [Block.empty_residual h M.site (fun x y _ _ => M.separates x y),sum_empty]
  have t : SmallTests.Test M.site M.law F (amplification δ η) (pairRate δ η) := by
    intro U _ π hp
    exact ⟨M.dominated U π hp,fun i hi j _ hij => pair_bound hp hi hij⟩
  have H := t.bound (amplification_ge_one M.delta M.eta) (Real.sqrt_nonneg _)
    (pairRate_lt M.delta M.eta) (card_pos.mpr hF) hf h
  rw [← mul_sum]
  exact H.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Global.cost_nonneg h M.site F))

lemma rules (m : ℕ) : Rules M.site M.law M.influence m (max 1 (1/δ)) (localCost δ η m) where
  one := localCost_ge M.delta M.eta m
  lpos := zero_le_one.trans (le_max_left _ _)
  nn := M.corollary_five_inputs.positive
  sym := M.influence_symm
  row := M.corollary_five_inputs.rows
  small F _ hf ρ h := by
    have hh := M.small F hf ρ h
    simpa only [mul_sum] using hh
  spill F j hj hd ρ h := by
    have hd0 := edge_nn M.corollary_five_inputs.positive F j
    refine Sweep.spill hj hd0 hd ?_ h
    intro π pin τ hτ hn
    exact Weak.two hτ hn (Global.pin_norm pin) _ _ (mul_nonneg (by norm_num) hd0)
      (block_dom pin hj (by linarith))

lemma starting_bound (m : ℕ) :
    ∃ K, 4 * localCost δ η m ≤ K ∧ All M.site M.law K := by
  let n := Fintype.card V
  refine ⟨max (4*localCost δ η m) (localCost δ η n),le_max_left _ _,?_⟩
  intro U ρ h
  exact (M.small U (card_le_univ U) ρ h).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Global.residual_nonneg h _ _))

lemma finish {p d : ℝ} {m T : ℕ} (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < d)
    (hc : 128*localCost δ η m*((1+(m:ℝ)^2)/d) ≤ 1)
    (av : Average M.influence d (max 1 (1/δ)) p m)
    (ht : Real.exp (-(T:ℝ)/4) + 2*Real.exp (T*Sweep.rate (max 1 (1/δ)))*
        (Sweep.factor m (max 1 (1/δ)) d*(p^m+p^m)) ≤ p^(EIconstant δ η)/2) :
    ∀ U π, Global.Pin M.site M.law U π →
      Global.AT M.site U π (2*(4*localCost δ η m/p^(EIconstant δ η))) := by
  have h0 := localCost_ge M.delta M.eta m
  have hA : 0 ≤ EIconstant δ η := by
    have hk := amplification_ge_one M.delta M.eta
    unfold EIconstant exponent momentConstant
    have hn : 0 ≤ amplification δ η := zero_le_one.trans hk
    positivity
  have hle : 4*localCost δ η m ≤ 4*localCost δ η m/p^(EIconstant δ η) :=
    le_div_iff₀ (Real.rpow_pos_of_pos hp _ ) |>.mpr
      (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one hp.le hp' hA))
  have H := absorb h0 hle (M.starting_bound m)
    (fun _ hk hb => improve M.entropic_independence M.law_sum (M.rules m) hd hc hp hp' av ht hk hb)
  exact fun _ _ pin => Sweep.pinned M.law_pos H pin

end WeightedPotts.Model
#print axioms WeightedPotts.Model.finish
