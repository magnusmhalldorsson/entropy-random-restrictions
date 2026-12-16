import LiveProof

/-!
# Deletion with a growing terminal size

Keep the factor b when normalising the convex potential. This puts m inside
the fifth root, which forces a linear terminal size for a bounded coefficient
on cliques. The same calculation applies with n divided by the independence
number on other graphs.
-/
noncomputable section
namespace Live
open Finset Real Deletion PairProjection
theorem terminal_scale {b m : ℝ} (hb : 0 < b) (hm : 1 ≤ m) :
    logPhi b (1/m) ≤ b * log m := by
  have ht := logPhi_terminal zero_lt_one le_rfl hm
  simpa only [logPhi, one_mul] using mul_le_mul_of_nonneg_left ht hb.le

theorem adjusted_average {b m n h W : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hm : 1 ≤ m)
    (hn : 0 < n) (hh : 0 < h) (tree : Certificate b m n h W) :
    ((n/h)/m)^b / (3 * exp 1 * 1) ≤ W/n := by
  have hm₀ := zero_lt_one.trans_le hm
  have hmain : target b m (h/n) ≤ W/n := by
    rw [le_div_iff₀ hn,mul_comm]
    exact certificate_lower hb hb1 tree
  apply le_trans _ hmain
  have hp : 0 < 3 * exp 1 := by positivity
  rw [mul_one, Real.rpow_def_of_pos (by positivity), ← Real.exp_log hp, ← Real.exp_sub,
    target, Real.exp_le_exp, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div (div_pos hn hh).ne' hm₀.ne']
  linarith only [logPhi_power hb hb1 hn hh,terminal_scale hb hm]

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
    [Nonempty V] [Nonempty A] {M : ChoiceLaw.Model V A} {x : V → A} {C : V → ℝ}
    {m : ℝ}

/-- A uniform lower bound in terms of both graph density and the terminal cutoff. -/
theorem growing (hB : 1001 ≤ (Fintype.card A : ℝ)) (hm : 1 ≤ m) (hx : abstains M x)
    (h : Proof m M x (M.prob (Mutual.reward (Fintype.card A))) C) :
    ((Fintype.card V : ℝ) / rank M / m) ^ (1/5 : ℝ) / (3 * Real.exp (11/10)) ≤
      (∑ i, C i) / Fintype.card V := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 0 < (rank M : ℝ) := by exact_mod_cast rank_pos M
  have hm₀ := zero_lt_one.trans_le hm
  have hd := (div_le_self (div_pos hn hh).le hm).trans (density M)
  have tree := reduce hB h ‹Nonempty V› hx rfl
  have cert := tree.toCertificate (b := Mutual.edgeExponent (Fintype.card A))
    (fun _ _ _ _ test => gibbs_cap hB test)
  obtain ⟨hb, hb1⟩ := Mutual.exponent_range hB
  simpa only [mul_one] using Mutual.fifth_power hB (div_pos (div_pos hn hh) hm₀) hd le_rfl
    (adjusted_average hb hb1 hm hn hh cert)
end Live
