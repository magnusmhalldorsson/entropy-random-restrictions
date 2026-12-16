import RewardBound
/-! Uniform mutual preferences with abstention and arbitrary real rewards in
the polynomial range. All constants are independent of n and R. -/
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block LocalComparison Real
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {δ R : ℝ} {n : ℕ}
local notation "N" => (Fintype.card V : ℝ)

def constant (δ : ℝ) := 1+1/δ+704*((1+δ)*(1+2*δ)/δ)

theorem numerical {m : ℝ} (hm : 1 ≤ m) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : 256 ≤ m^δ) (hr : 1 ≤ R) (hr' : R ≤ m^(1-δ)) :
    R/m ≤ 1/256 ∧ 1+1/δ + 352*(R/m)*factor δ (2*R) ≤ constant δ := by
  have hm' := zero_lt_one.trans_le hm
  have hpow := rpow_pos_of_pos hm' δ
  rw [rpow_sub hm',rpow_one] at hr'
  have hmR := (le_div_iff₀ hpow).mp hr'
  have hsmall : R/m ≤ 1/256 := by
    rw [div_le_div_iff₀ hm' (by norm_num)]
    nlinarith
  have hR := zero_lt_one.trans_le hr
  have ht : R ≤ m := by nlinarith [show R * 1 ≤ R * m^δ from mul_le_mul_of_nonneg_left (by linarith) hR.le]
  have hx : (2*R)^δ ≤ 2*m^δ := by
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le]
    exact mul_le_mul ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd').trans_eq
      (rpow_one _)) (rpow_le_rpow hR.le ht hd.le) (by positivity) (by norm_num)
  have hh : R/m * (2*R)^δ ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm']
    nlinarith only [mul_le_mul_of_nonneg_left hx hR.le,hmR]
  refine ⟨hsmall,add_le_add le_rfl ?_⟩
  unfold factor
  linarith only [mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ (1+δ)*(1+2*δ)/δ)]

theorem tensorisation (hd : 0 < δ) (hd' : δ ≤ 1) (hn : 256 ≤ N^δ)
    (hr : 1 ≤ R) (hr' : R ≤ N^(1-δ)) {S : Finset V} {ν : (V → V) → ℝ}
    (hp : Global.Pin v (law V R) S ν) : Global.AT v S ν (constant δ) := by
  have hm : 1 ≤ N := by exact_mod_cast Fintype.card_pos (α:=V)
  obtain ⟨h1,h2⟩ := numerical hm hd hd' hn hr hr'
  intro ρ hρ hs
  exact (upper ⟨hr,h1⟩ hp hd ρ hρ hs).trans
    (mul_le_mul_of_nonneg_right h2 (Global.cost_nonneg hρ v S))

theorem mixing [NeZero n] (hd : 0 < δ) (hd' : δ ≤ 1) (hn : 256 ≤ (n:ℝ)^δ)
    (hr : 1 ≤ R) (hr' : R ≤ (n:ℝ)^(1-δ))
    {ρ : (Fin n → Fin n) → ℝ} (hp : ∀ x, 0 ≤ ρ x) (hρ : ∑ x, ρ x = 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) {t : ℕ}
    (ht : (4+10*constant δ)*(n:ℝ)*Real.log (n/ε) ≤ (t:ℝ)) :
    Mixing.tv (Mixing.run (fun i => outside v {i}) (law (Fin n) R) ρ t)
      (law (Fin n) R) ≤ ε := by
  have hm : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h : Small (Fin n) R := ⟨hr,by simpa only [Fintype.card_fin] using
    (numerical hm hd hd' hn hr hr').1⟩
  have pin := Global.pin_root v (law_sum (V:=Fin n) R)
  have ha := tensorisation hd hd' (by simpa only [Fintype.card_fin] using hn)
    hr (by simpa only [Fintype.card_fin] using hr') pin
  have hs : Supported ρ (law (Fin n) R) :=
    ⟨hp,nn R,fun x _ => law_pos R x⟩
  have hg : Real.log (2*R) ≤ 2*(n:ℝ)^(1:ℝ) := by
    have hle := rn h
    rw [Fintype.card_fin] at hle
    rw [Real.rpow_one]
    exact (Real.log_le_sub_one_of_pos (by linarith : 0 < 2*R)).trans (by linarith)
  have hc : 0 < constant δ := by unfold constant; positivity
  refine Global.mixing_time (Nat.pos_of_ne_zero (NeZero.ne n)) hc ha
    (fun _ _ h => funext h) ((test h pin hd).amplify (nn R))
    (by change (1:ℝ) ≤ 2*R; linarith) (by norm_num) (by norm_num) hg hs hρ (law_sum R) he he' ?_
  convert ht using 1
  ring
end Clique.Range
