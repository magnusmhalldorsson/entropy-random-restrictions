import CliqueTilt
import CliqueResponse
import CliqueMix
import LiveProof

/-!
# The same clique law has a bounded entropy constant and expensive deletion certificates

Each person can select another person or abstain. There are n labels at each
site, and label i at site i represents abstention. The model has weight
R per reciprocal pair. All estimates here concern the original site variables.
-/
noncomputable section
namespace Clique
open EntropyBridge Finset Block CliqueBounds
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {R : ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "r" => Mutual.reward (Fintype.card V)

theorem identities (hR : 1 ≤ R) : Identities V R where
  choice := fun hi => Clique.choice hR hi
  inactive := fun hj hb hi => Clique.inactive hR hj hb hi
  tilt := fun hj hb hi => Clique.tilt hR hj hb hi

omit [DecidableEq V] [Nonempty V] in
theorem parameters (hn : 10^12 ≤ N) : 10000 ≤ r ∧ r^3 = N ∧ r/N ≤ 1/2 := by
  have hb : 1001 ≤ N := by linarith
  obtain ⟨hR,hc⟩ := Mutual.reward_properties hb
  have hl : 10000 ≤ r := by
    by_contra! ht
    have hh := mul_pos (sub_pos.mpr ht) (show 0 < r^2 + 10000*r + 100000000 by
      have hp := zero_lt_one.trans_le hR
      positivity)
    linarith only [hh,hc,hn]
  exact ⟨hl,hc,(Mutual.cubic_cutoff (by linarith) hR hc).le.trans (by norm_num)⟩

/-- All local estimates are consequences of the explicit weight. -/
theorem tests (hn : 10^12 ≤ N) : Bounds v (law V r) N r (base r) := by
  obtain ⟨h₁,h₂,h₃⟩ := parameters hn
  have hR : 1 ≤ r := by linarith
  have hRN : r ≤ N := (div_le_one (by linarith : 0 < N)).mp (h₃.trans (by norm_num))
  have E := identities (V:=V) hR
  exact ⟨rfl,h₁,h₂,fun _ _ hi x _ a => E.bounds hR hi x a,
    fun _ _ hi x _ _ ha => E.free_bound hR hRN hi x ha,
    fun _ _ hi _ hj hij x _ a b => E.change hR h₃ hi hj hij x a b⟩

theorem entropy (hn : 10^12 ≤ N) : Global.AT v univ (law V r) 150000 :=
  (tests hn).at_bound (law_sum _) (fun _ _ _ _ h => funext h)

theorem rank_one : Live.rank (model V) = 1 := by
  obtain ⟨s,hs,he⟩ := Live.max_set (model V)
  refine le_antisymm ?_ (Live.rank_pos _)
  rw [← he, card_le_one]
  intro i hi j hj
  by_contra h
  exact hs i hi j hj (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)

omit [Nonempty V] in
theorem no_bonus : Live.abstains (model V) id :=
  fun _ _ h => Ne.symm (mem_erase.mp h).1

theorem deletion {m : ℝ} (hn : 1001 ≤ N) (hm : 1 ≤ m)
    {C : V → ℝ} (cert : Live.Proof m (model V) id (law V r) C) :
    N ^ (1/5 : ℝ) / (3 * Real.exp (11/10) * m) ≤ (∑ i, C i) / N := by
  have h := Live.lower hn hm no_bonus cert
  simpa only [rank_one,Nat.cast_one,div_one] using h

/-- One and the same probability law on one and the same product space. -/
theorem separation (hn : 10^12 ≤ N) (m : ℝ) (hm : 1 ≤ m) :
    Global.AT v univ (law V r) 150000 ∧
    ∀ C : V → ℝ, Live.Proof m (model V) id (law V r) C →
      ∃ i, N ^ (1/5 : ℝ) / (3 * Real.exp (11/10) * m) ≤ C i := by
  refine ⟨entropy hn,fun C cert => ?_⟩
  have h := Live.some_large (by linarith : 1001 ≤ N) hm no_bonus cert
  simpa only [rank_one,Nat.cast_one,div_one] using h

/-- Worst-start guarantee in units of single-person heat-bath updates. -/
theorem mixing {n : ℕ} [NeZero n] (hn : 10^12 ≤ (n:ℝ))
    {ρ : (Fin n → Fin n) → ℝ}
    (h : Supported ρ (law (Fin n) (Mutual.reward n))) (hρ : ∑ x, ρ x = 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) {t : ℕ}
    (ht : 1200004 * (n : ℝ) * Real.log (n/ε) ≤ (t:ℝ)) :
    Mixing.tv (Mixing.run (fun i => outside v {i}) (law (Fin n) (Mutual.reward n)) ρ t)
      (law (Fin n) (Mutual.reward n)) ≤ ε := by
  have hb := tests (V:=Fin n) (by simpa only [Fintype.card_fin] using hn)
  rw [Fintype.card_fin] at hb
  exact hb.mixing_time (law_sum _) (fun _ _ h' => funext h') h hρ he he' ht

end Clique
