import TreeAverage
import PottsRules

/-! # Corollary 9. A common constant for the whole class

Both constants are chosen before the number of vertices, graph, palette,
lists, weights, agreement factors and absolute slack. -/
open EntropyBridge Finset SpectralEntropy Sweep
noncomputable section
namespace WeightedPotts.Model

def PinnedConclusion (δ η C : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} {S : ℝ} (M : Model G q δ S η) U π, Global.Pin M.site M.law U π →
      Global.AT M.site U π C

def MixingConclusion (δ η B : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {q : ℕ} {S : ℝ} (M : Model G q δ S η) {ρ : M.State → ℝ},
    Supported ρ M.law → (∑ x, ρ x = 1) →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/2 → ∀ {t : ℕ}, B*n*Real.log (n/ε) ≤ (t : ℝ) →
      Mixing.tv (Mixing.run (fun i => outside M.site {i}) M.law ρ t) M.law ≤ ε

lemma mixing_of_pinned {δ η C : ℝ} (hd : 0 < δ) (he : 0 < η)
    (hC : 1 ≤ C) (ht : PinnedConclusion δ η C) :
    ∃ B : ℝ, 0 < B ∧ MixingConclusion δ η B := by
  let K := amplification δ η
  have hk : 1 ≤ K := amplification_ge_one hd he
  have h0 := Real.log_nonneg hk
  have hc := zero_lt_one.trans_le hC
  refine ⟨4+C*(2*Real.log K+0+5),by positivity,?_⟩
  intro n hn G inst q S M ρ h hr ε hε hε' t ht'
  exact Global.mixing_time (c := Real.log K) (d := 0) hn hc
    (ht M univ _ (Global.pin_root _ M.law_sum)) M.separates
    M.dominated hk h0 le_rfl (by simp [K]) h hr M.law_sum hε hε' ht'

theorem corollary_nine (δ η : ℝ) (hd : 0 < δ) (he : 0 < η) :
    ∃ C B : ℝ, 1 ≤ C ∧ 0 < B ∧ PinnedConclusion δ η C ∧ MixingConclusion δ η B := by
  let A := EIconstant δ η
  let L := max 1 (1/δ)
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  obtain ⟨m,hm⟩ := schedule A L hL
  let c := localCost δ η m
  have hc : 1 ≤ c := localCost_ge hd he m
  have hc0 := zero_lt_one.trans_le hc
  let d := 128*c*(1+(m:ℝ)^2)
  have hd0 : 0 < d := by unfold d; positivity
  have hsmall : 128*c*((1+(m:ℝ)^2)/d) ≤ 1 := by
    rw [← mul_div_assoc,show 128*c*(1+(m:ℝ)^2) = d from rfl,div_self hd0.ne']
  have hD : 0 ≤ Sweep.factor m L d := by unfold Sweep.factor; positivity
  obtain ⟨T,p,hp,hp',hT⟩ := hm _ hD
  let C := 2*(4*c/p^A)
  have hA : 0 ≤ A := by
    have hn : 0 ≤ amplification δ η := zero_le_one.trans (amplification_ge_one hd he)
    unfold A EIconstant exponent momentConstant
    positivity
  have hC : 1 ≤ C := by
    have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hp A)).mpr
      (mul_le_of_le_one_right (by positivity : 0 ≤ 4*c) (Real.rpow_le_one hp.le hp' hA))
    unfold C
    linarith
  have hpin : PinnedConclusion δ η C := by
    intro V fv dv G dg q S M
    have av : Average M.influence d L p m :=
      tree_average M.influence hd0.le (pow_pos hp m).le hL M.corollary_five_inputs.positive
        M.corollary_five_inputs.rows hp hp' m
    exact M.finish hp hp' hd0 hsmall av hT
  obtain ⟨B,hB,hb⟩ := mixing_of_pinned hd he hC hpin
  exact ⟨C,B,hC,hB,hpin,hb⟩

end WeightedPotts.Model
#print axioms WeightedPotts.Model.corollary_nine
