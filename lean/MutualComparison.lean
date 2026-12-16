import TerminalSize
import SharperClique
import LiveEntropy

/-!
# Main comparison on one explicit family

The free-site local entropy costs use conditioning on every other site.
The uniform upper bound holds for arbitrary pins. The lower bound concerns
the coefficients of a specified deletion rule even at the empty pinning.
The two statements have different quantifiers, and there is no contradiction.
-/
noncomputable section
namespace Clique
open Finset EntropyBridge Real
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
local notation "N" => (Fintype.card V : ℝ)
local notation "r" => Mutual.reward (Fintype.card V)

theorem uniform_pinned (hn : 10^12 ≤ N) {S : Finset V} {ν : (V → V) → ℝ}
    (hp : Global.Pin v (law V r) S ν) : Global.AT v S ν 1805 := by
  have hs : 100 ≤ √r := by
    have h₁ := (parameters hn).1
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hu : 5 + 180000 / √r ≤ 1805 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < √r)]
    linarith
  intro ρ h he
  exact (quarter_pinned hn hp ρ h he).trans
    (mul_le_mul_of_nonneg_right hu (Global.cost_nonneg h v _))

/-- Common-law comparison with a potentially size-dependent terminal cutoff.
No upper estimates or existence of a certificate are hypotheses. -/
theorem comparison (hn : 10^12 ≤ N) (m : ℝ) (hm : 1 ≤ m) :
    (∀ S ν, Global.Pin v (law V r) S ν → Global.AT v S ν (5 + 180000 / √r)) ∧
    (∃ D : ℝ, 0 ≤ D ∧ Live.Rule m (model V) id (law V r) (fun _ => D)) ∧
    (∀ C : V → ℝ, Live.Proof m (model V) id (law V r) C →
      (N/m) ^ (1/5 : ℝ) / (3 * exp (11/10)) ≤ (∑ i, C i) / N) ∧
    (∀ C : V → ℝ, Live.Rule m (model V) id (law V r) C →
      ∀ D : ℝ, (∀ i, C i ≤ D) → N ≤ m * (3 * exp (11/10) * D)^5) :=
  ⟨fun _ _ hp => quarter_pinned hn hp, exists_certificate hm,
    fun _ cert => growing_average (by linarith) hm cert,
    fun _ cert _ bd => terminal_size (by linarith) hm cert bd⟩

/-- Explicit update count, for any starting distribution including point masses. -/
theorem worst_start {n : ℕ} [NeZero n] (hn : 10^12 ≤ (n:ℝ))
    {ρ : (Fin n → Fin n) → ℝ} (hp : ∀ x, 0 ≤ ρ x) (hρ : ∑ x, ρ x = 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) {t : ℕ}
    (ht : 14444 * (n : ℝ) * Real.log (n/ε) ≤ (t:ℝ)) :
    Mixing.tv (Mixing.run (fun i => outside v {i}) (law (Fin n) (Mutual.reward n)) ρ t)
      (law (Fin n) (Mutual.reward n)) ≤ ε := by
  have hn' : 10^12 ≤ (Fintype.card (Fin n):ℝ) := by simpa using hn
  have hb := tests hn'
  have hat := uniform_pinned hn' (Global.pin_root v (law_sum _))
  rw [Fintype.card_fin] at hb hat
  have h : Supported ρ (law (Fin n) (Mutual.reward n)) :=
    ⟨hp,fun x => (law_pos _ x).le,fun x _ => law_pos _ x⟩
  have hg : Real.log hb.test.K ≤ 1*(n:ℝ)^(1:ℝ) := by
    rw [one_mul, Real.rpow_one]
    have hr := hb.pos
    refine (Real.log_le_sub_one_of_pos (show 0 < (Mutual.reward n)^2 by positivity)).trans ?_
    have hu : 0 ≤ Mutual.reward n - 1 := by linarith [hb.large]
    linarith only [hb.cube,mul_nonneg (sq_nonneg (Mutual.reward n)) hu]
  refine Global.mixing_time (NeZero.pos n) (by norm_num : (0:ℝ)<1805) hat
    (fun _ _ hh => funext hh) (hb.test.amplify h.right) hb.test.K1 zero_le_one zero_le_one hg
    h hρ (law_sum _) he he' ?_
  norm_num
  exact ht

end Clique
