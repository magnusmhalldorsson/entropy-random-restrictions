import RewardLower
/-! Uniform scalar estimates, with x = log (n/R). -/
noncomputable section
namespace Clique.Range
open Real Filter Topology LocalComparison

def benchmark (x R : ℝ) := 1 + log R/(2*x)
def slope (x R e : ℝ) := x / ((1+e)*(1+log R))
def tail (e x : ℝ) :=
  352 * ((7+2*x)*exp (-(e/(1+e)*x)) + factor (1/e) 4 * exp (-x))

theorem tail_zero {e : ℝ} (he : 0 < e) : Tendsto (tail e) atTop (𝓝 0) := by
  let c := e/(1+e)
  have hc : 0 < c := by unfold c; positivity
  have hf : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have h1 := tendsto_exp_neg_atTop_nhds_zero.comp hf
  have h2 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hf
  have hh := (((h1.const_mul 7).add (h2.const_mul (2/c))).add
    (tendsto_exp_neg_atTop_nhds_zero.const_mul (factor (1/e) 4))).const_mul 352
  simp only [Function.comp_def,pow_one,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards with x
  change 352 * (7 * exp (-(c*x)) + 2/c*(c*x*exp (-(c*x))) + _) =
    352 * ((7+2*x)*exp (-(c*x)) + _)
  field_simp

variable {e x R n C : ℝ}
theorem base_one (hx : 0 < x) (hr : 1 ≤ R) : 1 ≤ benchmark x R :=
  le_add_of_nonneg_right (div_nonneg (log_nonneg hr) (by positivity))

theorem parameters (he : 0 < e) (he' : e ≤ 1) (hx : 1 ≤ x) (hxe : 1/e ≤ x)
    (hr : 1 ≤ R) :
    0 < slope x R e ∧ slope x R e ≤ x ∧
    coeff (slope x R e) (1/e) ≤ (1+3*e)*benchmark x R ∧
    1/slope x R e + 3 + 2*slope x R e ≤ (7+2*x)*benchmark x R := by
  have hx' : 0 < x := by linarith
  have hl := log_nonneg hr
  have hb := base_one hx' hr
  have h0 : 0 < slope x R e := by unfold slope; positivity
  have hs : slope x R e ≤ x := div_le_self hx'.le (by nlinarith)
  have hi : 1/x ≤ e := (div_le_iff₀ hx').mpr (by linarith [(div_le_iff₀ he).mp hxe])
  have hz : 1/slope x R e = (1+e)*(1/x + 2*(benchmark x R - 1)) := by
    unfold slope benchmark
    field_simp; ring
  have h1 : 1/slope x R e ≤ (1+e)*2*(benchmark x R-1)+2*e := by
    rw [hz]
    nlinarith
  refine ⟨h0,hs,?_,?_⟩
  · unfold coeff
    rw [one_div_one_div,show 1/(2*slope x R e) = (1/slope x R e)/2 by ring]
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hb)]

theorem scale_exp (he : 0 < e) (hx : 0 < x) (hr : 1 ≤ R) :
    exp (-x) * (2*R)^slope x R e ≤ exp (-(e/(1+e)*x)) := by
  have hr' := zero_lt_one.trans_le hr
  have hl := log_nonneg hr
  have hs : 0 < slope x R e := by unfold slope; positivity
  have hh : log (2*R) ≤ 1+log R := by
    rw [log_mul (by norm_num) hr'.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [rpow_def_of_pos (by positivity : 0 < 2*R),← exp_add,exp_le_exp]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right hh hs.le) _).trans_eq ?_
  unfold slope
  field_simp; ring

theorem asym_upper (he : 0 < e) (he' : e ≤ 1) (hx : 1 ≤ x) (hxe : 1/e ≤ x)
    (hr : 1 ≤ R) (hsmall : tail e x ≤ e) :
    coeff (slope x R e) (1/e) + 352*exp (-x)*error (slope x R e) (1/e) R ≤
      (1+4*e)*benchmark x R := by
  obtain ⟨hs,_,hc,hb⟩ := parameters he he' hx hxe hr
  have hx' : 0 < x := by linarith
  have hr' := zero_lt_one.trans_le hr
  have h1 := base_one hx' hr
  have h2 := scale_exp he hx' hr
  have ha := mul_le_mul hb h2 (by positivity) (by nlinarith)
  have h3 : 0 ≤ factor (1/e) 4 * exp (-x) := by unfold factor; positivity
  have h4 := le_mul_of_one_le_right h3 h1
  have h5 := mul_le_mul_of_nonneg_right hsmall (by linarith : 0 ≤ benchmark x R)
  rw [tail] at h5
  rw [error, factor,show (1+slope x R e)*(1+2*slope x R e)/slope x R e =
      1/slope x R e + 3 + 2*slope x R e by field_simp; ring]
  linarith only [ha,h4,h5,hc]

theorem asym_lower (hn : 2 ≤ n) (hr : 1 ≤ R) (hx : 1 ≤ x)
    (hlog : x = log (n/R)) (hc : 0 ≤ C)
    (hb : log (n-1) + max 0 (log n - log R) ≤ C * (2 * log (n/R+2))) :
    (1-3/x)*benchmark x R ≤ C := by
  have hn' : 0 < n := by linarith
  have hr' := zero_lt_one.trans_le hr
  have hx' : 0 < x := by linarith
  have ht := hlog
  rw [log_div hn'.ne' hr'.ne'] at ht
  have hl : log n - 1 ≤ log (n-1) := by
    have hm := log_le_log hn' (show n ≤ 2*(n-1) by linarith)
    rw [log_mul (by norm_num) (by linarith)] at hm
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hu : log (n/R+2) ≤ x+2 := by
    have hd : 1 ≤ n/R := by linarith [log_le_sub_one_of_pos (div_pos hn' hr')]
    have hm := log_le_log (show 0 < n/R+2 by linarith) (show n/R+2 ≤ n/R*3 by linarith)
    rw [log_mul (by positivity) (by norm_num),← hlog] at hm
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hg : 2*x*benchmark x R = log n+x := by
    unfold benchmark
    field_simp; linarith
  have h1 := base_one hx' hr
  have h2 := mul_le_mul_of_nonneg_left hu hc
  have h3 : 2*x*benchmark x R-1 ≤ C*(2*(x+2)) := by
    linarith [le_max_right (0:ℝ) (log n - log R)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(x+2))
  refine le_trans ?_ h3
  rw [show (1-3/x)*benchmark x R*(2*(x+2)) =
      2*x*benchmark x R-2*benchmark x R-12*benchmark x R/x by field_simp; ring]
  linarith [div_nonneg (by linarith : 0 ≤ 12*benchmark x R) hx'.le]
end Clique.Range
