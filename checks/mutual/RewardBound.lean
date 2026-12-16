import RewardTests
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block LocalComparison CliqueBounds.Bounds
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {S : Finset V} {R s : ℝ} {ν : (V → V) → ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "α" => (R/N)
variable (h : Small V R) (hp : Global.Pin v (law V R) S ν) (hs : 0 < s)
include h
theorem sum_L (d : V × V) : ∑ c, L R c d ≤ 16*α := by
  have hn := size V
  have hr := pos h
  have ha := apos h
  have hg (j : V) : ∑ a, g R univ a j = 3*R := by
    simp only [g,mem_univ,true_and,sum_add_distrib,sum_ite_eq,if_true,sum_const,card_univ,nsmul_eq_mul]
    field_simp; linarith
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [L, ← mul_sum, f, sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,nsmul_eq_mul,hg]
  calc
    _ = 4*α*(3+12*α) := by field_simp; ring
    _ ≤ _ := by nlinarith [h.tiny]

theorem sum_H (d : V × V) : ∑ i, H R i d ≤ 6*α := by
  have hn := size V
  have ha := apos h
  simp only [H,← mul_sum,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
  calc
    _ = 2*(2*α+8*α^2) := by field_simp; ring
    _ ≤ _ := by nlinarith [h.tiny]

include hp hs
theorem colT (d : V × V) : ∑ c, (test h hp hs).T c d ≤ 64*α := by
  change ∑ c, (2+16*(1/8:ℝ))*L R c d ≤ _
  rw [← mul_sum]
  linarith [sum_L h d]

theorem colU (d : V × V) : ∑ i, (test h hp hs).U₀ i d ≤ 88*α := by
  change ∑ i, (2+16*(1/8:ℝ))*((∑ c, if (cells S).owner c = i then L R c d else 0) + H R i d) ≤ _
  rw [← mul_sum,sum_add_distrib,sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]
  linarith [sum_L h d,sum_H h d]

theorem pinned :
    Global.AT v S ν (1+1/s + 2*(88*α)*factor s (2*R)/(1-2*(64*α))) := by
  intro ρ hρ hn
  have e : 2*(64*α)<1 := by linarith [h.tiny]
  have m := (test h hp hs).uniform_AT (Global.pin_norm hp)
    (fun _ _ _ _ e => funext e) (colT h hp hs) (colU h hp hs) e (by linarith [apos h])
  rw [pin_cost hp hρ (fun _ _ e => funext e)]
  exact m ρ hρ hn

omit hp [DecidableEq V] in
theorem cost_bound :
    1+1/s + 2*(88*α)*factor s (2*R)/(1-2*(64*α)) ≤
    1+1/s + 352*α*factor s (2*R) := by
  have ha := apos h
  have hr := pos h
  have hf : 0 ≤ factor s (2*R) := by unfold factor; positivity
  have hd : 1/2 ≤ 1-2*(64*α) := by linarith [h.tiny]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hd).trans_eq ?_)
  ring

theorem upper : Global.AT v S ν (1+1/s + 352*α*factor s (2*R)) := by
  intro ρ hρ hn
  exact (pinned h hp hs ρ hρ hn).trans (mul_le_mul_of_nonneg_right (cost_bound h hs)
    (Global.cost_nonneg hρ v S))
end Clique.Range
