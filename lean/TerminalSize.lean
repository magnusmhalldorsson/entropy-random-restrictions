import GrowingTerminal
import CliqueSeparation
import LiveNonempty
import PinnedClique

/-! # Quantitative necessity of large terminal instances

The certificate is an input to the lower bound. Existence with some finite
coefficient is proved separately. The conclusion concerns the coefficients
obtainable from these rules on the given coordinates.
-/
noncomputable section
namespace Clique
open EntropyBridge Finset Real
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {m : ℝ} {C : V → ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "r" => Mutual.reward (Fintype.card V)

theorem entropy_pinned (hn : 10^12 ≤ N) {S : Finset V} {ν : (V → V) → ℝ}
    (hp : Global.Pin v (law V r) S ν) : Global.AT v S ν 150000 :=
  (tests hn).pinned (fun x => (law_pos _ x).le) (fun _ _ h => funext h) hp

/-- A finite coefficient certificate always exists, at every terminal cutoff. -/
theorem exists_certificate (hm : 1 ≤ m) :
    ∃ D : ℝ, 0 ≤ D ∧ Live.Rule m (model V) id (law V r) (fun _ => D) :=
  Live.rule_exists hm _ _ (law_pos _) (law_sum _)

theorem growing_average (hn : 1001 ≤ N) (hm : 1 ≤ m)
    (cert : Live.Proof m (model V) id (law V r) C) :
    (N/m) ^ (1/5 : ℝ) / (3 * exp (11/10)) ≤ (∑ i, C i) / N := by
  have h := Live.growing hn hm no_bonus cert
  simpa only [rank_one,Nat.cast_one,div_one] using h

theorem growing_bound (hn : 1001 ≤ N) (hm : 1 ≤ m)
    (cert : Live.Rule m (model V) id (law V r) C) :
    ∃ i, (N/m) ^ (1/5 : ℝ) / (3 * exp (11/10)) ≤ C i := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ C univ_nonempty
  refine ⟨i,(growing_average hn hm cert.toProof).trans ?_⟩
  rw [div_le_iff₀ (by linarith : 0 < N),mul_comm]
  simpa using sum_le_sum (s:=univ) fun j _ => hi j (mem_univ _)

/-- A uniform coefficient forces the terminal size to be at least a fixed
positive fraction of n. Here m may itself depend on the instance. -/
theorem terminal_size (hn : 1001 ≤ N) (hm : 1 ≤ m)
    (cert : Live.Rule m (model V) id (law V r) C) {D : ℝ} (bd : ∀ i, C i ≤ D) :
    N ≤ m * (3 * exp (11/10) * D)^5 := by
  obtain ⟨i,hi⟩ := growing_bound hn hm cert
  have ht := (div_le_iff₀ (by positivity : 0 < 3 * exp (11/10))).mp (hi.trans (bd i))
  rw [mul_comm D] at ht
  have hm₀ := zero_lt_one.trans_le hm
  have hp : 0 ≤ N/m := by positivity
  have hw := pow_le_pow_left₀ (Real.rpow_nonneg hp _) ht 5
  rw [← Real.rpow_mul_natCast hp,show (1/5:ℝ) * (↑(5:ℕ) : ℝ) = 1 by norm_num,Real.rpow_one] at hw
  rw [mul_comm m]
  exact (div_le_iff₀ hm₀).mp hw

end Clique
