import PottsInputs
/-! # Growing sets by one vertex
A step from F to F + j is weighted by the sum of interactions from F to j.
Fuel counts the number of distinct new vertices still required. The small
positive term q ensures that even an isolated vertex has a positive score. -/
noncomputable section
open Finset EntropyBridge
namespace Sweep
variable {V : Type} [Fintype V] [DecidableEq V]
def edge (J : V → V → ℝ) (F : Finset V) (j : V) := ∑ i ∈ F, J i j
def tree (J : V → V → ℝ) (d q : ℝ) (U : Finset V) : ℕ → Finset V → ℝ
  | 0, _ => 1
  | n+1, F => q + d * ∑ j ∈ U \ F, edge J F j * tree J d q U n (insert j F)
def score (J : V → V → ℝ) (d q : ℝ) (U : Finset V) (m : ℕ) (F : Finset V) :=
  tree J d q U (m+1-F.card) F
end Sweep
