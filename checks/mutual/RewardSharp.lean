import RewardAsymptotics
noncomputable section
namespace Clique.Range
open Real Filter Topology Finset EntropyBridge

/-- A bound on the original law, or on the original law and every pinning.
For n=0 the chain is vacuous. -/
def Valid (n : ℕ) (R : ℝ) (pins : Bool) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ [NeZero n], Global.AT v univ (law (Fin n) R) C ∧
    (pins = true → ∀ S ν, Global.Pin v (law (Fin n) R) S ν → Global.AT v S ν C)

def optimal (n : ℕ) (R : ℝ) (pins : Bool) := sInf {C | Valid n R pins C}

variable {R e x C γ : ℝ} {n : ℕ} {pins : Bool}

theorem below (hv : Valid n R pins C) : optimal n R pins ≤ C :=
  csInf_le (show BddBelow {D | Valid n R pins D} from ⟨0,fun _ h => h.1⟩) hv

theorem endpoint_bound (hn : 2 ≤ (n:ℝ)) (hr : 1 ≤ R) (hv : Valid n R pins C) :
    log ((n:ℝ)-1) + max 0 (log (n:ℝ) - log R) ≤ C * (2*log ((n:ℝ)/R+2)) := by
  haveI : NeZero n := ⟨by intro e; rw [e] at hn; norm_num at hn⟩
  have hh : 1 < (Fintype.card (Fin n):ℝ) := by rw [Fintype.card_fin]; linarith
  simpa only [Fintype.card_fin] using lower hh hr hv.1 hv.2.1

theorem valid_upper (pins : Bool) (he : 0 < e) (he' : e ≤ 1) (hx : 256 ≤ x)
    (hxe : 1/e ≤ x) (hr : 1 ≤ R) (hh : tail e x ≤ e) (hlog : x = log ((n:ℝ)/R)) :
    Valid n R pins ((1+4*e)*benchmark x R) := by
  have hx' : 0 < x := by linarith
  have hb := base_one hx' hr
  refine ⟨by nlinarith,?_⟩
  intro inst
  have hr' := zero_lt_one.trans_le hr
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero inst.out
  have eq : exp (-x) = R / (Fintype.card (Fin n):ℝ) := by
    rw [Fintype.card_fin,exp_neg,hlog,exp_log (by positivity),inv_div]
  have sm : Small (Fin n) R := by
    refine ⟨hr,?_⟩
    rw [← eq,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp x])
  have h0 := (parameters he he' (by linarith) hxe hr).1
  have hm := asym_upper he he' (by linarith) hxe hr hh
  rw [eq] at hm
  have m (S : Finset (Fin n)) (ν : (Fin n → Fin n) → ℝ)
      (hp : Global.Pin v (law (Fin n) R) S ν) :
      Global.AT v S ν ((1+4*e)*benchmark x R) := by
    intro ρ hρ hnorm
    exact (two_orders sm hp h0 (one_div_pos.mpr he) ρ hρ hnorm).trans
      (mul_le_mul_of_nonneg_right hm (Global.cost_nonneg hρ v S))
  exact ⟨m _ _ (Global.pin_root v (law_sum R)),fun _ => m⟩

/-- Uniform sharp constant when n/R tends to infinity, including sequences
for which the tensorisation constant itself tends to infinity. -/
theorem sharp (r : ℕ → ℝ) (pins : Bool) (hr : ∀ᶠ n in atTop, 1 ≤ r n)
    (hg : Tendsto (fun n : ℕ => (n:ℝ)/r n) atTop atTop) :
    Tendsto (fun n : ℕ => optimal n (r n) pins /
      benchmark (log ((n:ℝ)/r n)) (r n)) atTop (𝓝 1) := by
  have hx := tendsto_log_atTop.comp hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := min 1 (ε/5)
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := min_le_left _ _
  have he5 : 5*e ≤ ε := by linarith [show e ≤ ε/5 from min_le_right _ _]
  filter_upwards [hr,hx.eventually_ge_atTop 256,hx.eventually_ge_atTop (1/e),
    hx.eventually ((tail_zero he).eventually_lt_const he),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 2] with n hR hn ht hh hn'
  let x := log ((n:ℝ)/r n)
  change 256 ≤ x at hn
  change 1/e ≤ x at ht
  have hx' : 0 < x := by linarith
  have hb := zero_lt_one.trans_le (base_one hx' hR)
  have hv := valid_upper (n:=n) pins he he' hn ht hR hh.le rfl
  have hlo : (1-3/x)*benchmark x (r n) ≤ optimal n (r n) pins := by
    refine le_csInf (Set.nonempty_of_mem hv) ?_
    intro D hd
    exact asym_lower hn' hR (by linarith) rfl hd.1 (endpoint_bound hn' hR hd)
  have lo := (le_div_iff₀ hb).mpr hlo
  have up := (div_le_iff₀ hb).mpr (below hv)
  have hs : 3/x ≤ 3*e := by
    rw [div_le_iff₀ hx']; linarith [(div_le_iff₀ he).mp ht]
  change dist (optimal n (r n) pins / benchmark x (r n)) 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem power_limit (pins : Bool) (hγ : 0 ≤ γ) (hγ' : γ < 1) :
    Tendsto (fun n : ℕ => optimal n ((n:ℝ)^γ) pins) atTop
      (𝓝 (1 + γ/(2*(1-γ)))) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hr : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)^γ := by
    filter_upwards [hn.eventually_ge_atTop 1] with n h using one_le_rpow h hγ
  have hg : Tendsto (fun n : ℕ => (n:ℝ)/(n:ℝ)^γ) atTop atTop := by
    refine ((tendsto_rpow_atTop (sub_pos.mpr hγ')).comp hn).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with n h
    simp [rpow_sub h]
  have hl := (sharp (fun n => (n:ℝ)^γ) pins hr hg).mul_const (1+γ/(2*(1-γ)))
  rw [one_mul] at hl
  apply hl.congr'
  filter_upwards [hn.eventually_gt_atTop 1] with n h
  have h0 := zero_lt_one.trans h
  have hp := log_pos h
  have hd := sub_pos.mpr hγ'
  have eq : benchmark (log ((n:ℝ)/(n:ℝ)^γ)) ((n:ℝ)^γ) = 1+γ/(2*(1-γ)) := by
    unfold benchmark
    rw [log_div h0.ne' (rpow_pos_of_pos h0 γ).ne',log_rpow h0,
      show log (n:ℝ) - γ*log (n:ℝ) = (1-γ)*log (n:ℝ) by ring]
    field_simp
  rw [eq,div_mul_cancel₀ _ (by positivity)]
end Clique.Range
