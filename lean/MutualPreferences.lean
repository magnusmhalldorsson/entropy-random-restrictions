import PrefixEI
import MutualComparison
import LiveFunctional

/-!
# Mutual preferences and the limits of a particular deletion induction

All public statements below start from the same finite Gibbs law. There are
no input witnesses for entropic independence, individual-choice influence,
spectral stability, retention, or the existence of a deletion certificate.
For the formal time bound see Clique.worst_start in MutualComparison.lean.
-/
noncomputable section
namespace Clique
open EntropyBridge Finset Real
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
local notation "N" => (Fintype.card V : ℝ)
local notation "r" => Mutual.reward (Fintype.card V)

theorem entropic_independence (hn : 10^12 ≤ N) :
    UniformEI v (law V r) 12387 :=
  Prefix.uniform (tests hn) (fun x => (law_pos _ x).le) (fun _ _ h => funext h)

/-- Retain each site independently with any common probability in (0,1].
The expectation is under the independent subset weights on S. -/
theorem retention (hn : 10^12 ≤ N) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {S : Finset V} {ν ρ : (V → V) → ℝ} (pin : Global.Pin v (law V r) S ν)
    (h : Supported ρ ν) (hnorm : ∑ x, ρ x = 1) :
    p ^ (12387:ℝ) * kl ρ ν ≤ ∑ U, Independent.weight S p U * residual v ρ ν U :=
  Independent.retention (entropic_independence hn) pin hp hp' h hnorm

/-- Independent-restriction proof. The per-exterior comparisons use the
actual matrix caps and the inverse from the spectral-radius condition. -/
theorem random_restrictions (hn : 10^12 ≤ N) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∀ S ν, Global.Pin v (law V r) S ν →
      Global.AT v S ν (max 1 (150000 / p ^ (12387:ℝ))) :=
  (tests hn).bernoulli (fun x => (law_pos _ x).le) (fun _ _ h => funext h)
    (entropic_independence hn) hp hp'

/-- Compare directly in the language of nonnegative functions. The first
clause is true tensorisation. The second gives non-vacuity. The third and
fourth constrain every certificate in the specified deletion class. -/
theorem functional_separation (hn : 10^12 ≤ N) (m : ℝ) (hm : 1 ≤ m) :
    (∀ a : V, Live.WeightedAT (law V r) a (fun _ => 5 + 180000 / √r)) ∧
    (∃ D : ℝ, 0 ≤ D ∧ Live.Functional m (model V) id (law V r) (fun _ => D)) ∧
    (∀ C : V → ℝ, Live.Functional m (model V) id (law V r) C →
      (N/m) ^ (1/5 : ℝ) / (3 * exp (11/10)) ≤ (∑ i, C i) / N) ∧
    (∀ C : V → ℝ, Live.Functional m (model V) id (law V r) C →
      ∀ D : ℝ, (∀ i, C i ≤ D) → N ≤ m * (3 * exp (11/10) * D)^5) :=
  ⟨fun a => Live.weighted_of_global (law_pos _) (law_sum _) a (quarter_entropy hn),
    Live.functional_exists hm _ _ (law_pos _) (law_sum _),
    fun _ cert => growing_average (by linarith) hm cert.toRule.toProof,
    fun _ cert _ bd => terminal_size (by linarith) hm cert.toRule bd⟩
end Clique
