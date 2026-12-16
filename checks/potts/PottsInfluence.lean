import PottsEntropy

/-! # Single-coordinate changes of the conditional law -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

lemma kernel_sum (i : V) (z : M.State) : (∑ a : Fin q, M.kernel i z.val a.val) = 1 := by
  have hm : 0 < marginal (outside M.site {i}) M.law (outside M.site {i} z) :=
    (M.law_pos z).trans_le (single_le_sum (fun x _ => (M.law_pos x).le)
      (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  simp_rw [← M.single_law i z, marginal_sum, given_sum _ _ hm]

lemma score_change (i j : V) (x y : M.State)
    (hxy : ∀ k, k ≠ i → k ≠ j → x.val k = y.val k) (a : Fin q) (ha : a.val ∈ M.A i) :
    M.score i x.val a.val - M.score i y.val a.val ≤
      if M.site j y = a then M.loss i j else 0 := by
  let R := M.w i a.val * ∏ k ∈ univ.erase j, M.agreeFactor i k a.val x.val
  have hE : (∏ k ∈ univ.erase j, M.agreeFactor i k a.val y.val) =
      ∏ k ∈ univ.erase j, M.agreeFactor i k a.val x.val := by
    apply prod_congr rfl
    intro k hk
    by_cases h : k = i
    · subst k; simp [agreeFactor]
    simp only [agreeFactor, hxy k h (mem_erase.mp hk).1]
  have hR : 0 ≤ R := mul_nonneg (M.fields i _ ha).1.le
    (prod_nonneg fun k _ => (M.factor_bounds _ _ _ _).1)
  have hR' : R ≤ 1 := (mul_le_of_le_one_right (M.fields i _ ha).1.le
    (prod_le_one (fun k _ => (M.factor_bounds i k a.val x.val).1)
    (fun k _ => (M.factor_bounds i k a.val x.val).2))).trans (M.fields _ _ ha).2
  have hx : M.score i x.val a.val = R * M.agreeFactor i j a.val x.val := by
    unfold score R
    rw [mul_assoc,prod_erase_mul _ _ (mem_univ j)]
  have hy : M.score i y.val a.val = R * M.agreeFactor i j a.val y.val := by
    unfold score R
    rw [← hE, mul_assoc,prod_erase_mul _ _ (mem_univ j)]
  rw [hx,hy]
  refine le_trans (sub_le_sub (mul_le_of_le_one_right hR (M.factor_bounds i j a.val x.val).2) (le_refl _)) ?_
  have he : M.site j y = a ↔ y.val j = a.val := Fin.ext_iff
  rw [show R - R * M.agreeFactor i j a.val y.val = R * (1 - M.agreeFactor i j a.val y.val) by ring]
  by_cases ht : y.val j = a.val
  · rw [if_pos (he.mpr ht)]
    have eq : 1 - M.agreeFactor i j a.val y.val = M.loss i j := by
      by_cases h : G.Adj i j <;> simp [agreeFactor,loss,h,ht]
    rw [eq]
    exact mul_le_of_le_one_left (M.loss_bounds _ _).1 hR'
  · simp [agreeFactor, ht, he]

lemma kernel_excess (i j : V) (x y : M.State)
    (hxy : ∀ k, k ≠ i → k ≠ j → x.val k = y.val k)
    (hd : M.denom i y.val ≤ M.denom i x.val) (a : Fin q) :
    M.kernel i x.val a.val - M.kernel i y.val a.val ≤
      if M.site j y = a then M.loss i j / S else 0 := by
  have h0 := (M.loss_bounds i j).1
  have hS := M.slack
  have hs : S ≤ M.denom i x.val :=
    (le_sub_iff_add_le'.mpr (M.surplus i)).trans (M.denom_bounds i x.val).1
  unfold kernel
  split_ifs with h ha
  · have hsc := M.score_change i j x y hxy a h
    rw [if_pos ha] at hsc
    have h1 := div_le_div_of_nonneg_left (M.score_bounds i y.val a.val h).1 (M.denom_pos i y.val) hd
    refine le_trans (sub_le_sub (le_refl _) h1) ?_
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right hsc (M.denom_pos _ _).le).trans
      (div_le_div_of_nonneg_left h0 hS hs)
  · have hsc := M.score_change i j x y hxy a h
    rw [if_neg ha] at hsc
    exact sub_nonpos.mpr ((div_le_div_of_nonneg_right (sub_nonpos.mp hsc)
      (M.denom_pos _ _).le).trans
        (div_le_div_of_nonneg_left (M.score_bounds i y.val a.val h).1 (M.denom_pos i y.val) hd))
  · exact (sub_self _).le.trans (div_nonneg h0 hS.le)
  · exact (sub_self _).le

def influence (i j : V) := M.loss i j / S
lemma influence_symm (i j : V) : M.influence i j = M.influence j i := by
  by_cases h : G.Adj i j
  · simp [influence,loss,h,h.symm,Sym2.eq_swap (a := j) (b := i)]
  · simp [influence,loss,h,show ¬ G.Adj j i from fun he => h he.symm]

lemma row_bound (i : V) : (∑ j, M.influence i j) ≤ 1 / δ := by
  unfold influence loss
  rw [← Finset.sum_div, ← degree_eq, div_le_div_iff₀ M.slack M.delta, one_mul,mul_comm]
  exact M.relative i

lemma kernel_tv_aux (i j : V) (x y : M.State)
    (hxy : ∀ k, k ≠ i → k ≠ j → x.val k = y.val k)
    (hd : M.denom i y.val ≤ M.denom i x.val) :
    Mixing.tv (fun a : Fin q => M.kernel i x.val a.val)
      (fun a => M.kernel i y.val a.val) ≤ M.influence i j := by
  let b := fun a => if M.site j y = a then M.influence i j else 0
  have hb (a) : 0 ≤ b a := by
    unfold b
    split
    · exact div_nonneg (M.loss_bounds _ _).1 M.slack.le
    · exact le_rfl
  have hsum : (∑ a, b a) = M.influence i j := by simp [b]
  unfold Mixing.tv
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ a : Fin q, (2 * b a - (M.kernel i x.val a.val - M.kernel i y.val a.val)) := by
      apply sum_le_sum
      intro a _
      have he : M.kernel i x.val a.val - M.kernel i y.val a.val ≤ b a :=
        M.kernel_excess i j x y hxy hd a
      exact abs_le.mpr ⟨by linarith [hb a],by linarith⟩
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hsum, M.kernel_sum, M.kernel_sum]
      ring

lemma kernel_tv (i j : V) (x y : M.State)
    (hxy : ∀ k, k ≠ i → k ≠ j → x.val k = y.val k) :
    Mixing.tv (fun a : Fin q => M.kernel i x.val a.val)
      (fun a => M.kernel i y.val a.val) ≤ M.influence i j := by
  rcases le_total (M.denom i y.val) (M.denom i x.val) with h|h
  · exact M.kernel_tv_aux _ _ _ _ hxy h
  · simpa only [Mixing.tv, abs_sub_comm] using
      M.kernel_tv_aux i j y x (fun k hi hj => (hxy k hi hj).symm) h

/-- The TV estimate is stated for actual conditional laws of every pin. -/
theorem direct {U : Finset V} {π : M.State → ℝ} (hp : Global.Pin M.site M.law U π)
    (i j : V) (hi : i ∈ U) (x y : M.State) (hx : 0 < π x) (hy : 0 < π y)
    (hxy : ∀ k, k ≠ i → k ≠ j → M.site k x = M.site k y) :
    Mixing.tv
      (marginal (M.site i) (given (outside M.site {i}) π (outside M.site {i} x)))
      (marginal (M.site i) (given (outside M.site {i}) π (outside M.site {i} y))) ≤
        M.influence i j := by
  rw [funext (heat_bath hp hi x hx),funext (heat_bath hp hi y hy)]
  exact M.kernel_tv _ _ _ _ fun k hi hj => congrArg Fin.val (hxy k hi hj)

end WeightedPotts.Model
