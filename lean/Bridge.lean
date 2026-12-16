import Rows
import Partition

/-!
# Interpreting tested block rows as estimates at individual sites

All constants and block weights may depend on a feasible exterior, while
the vector charged to the sites is uniform over exteriors. This permits
taking a maximum after summing the regular output rows.
-/
noncomputable section
namespace Global
open EntropyBridge Finset

variable {Ω ι X B : Type*} [Fintype Ω] [Fintype ι] [Fintype X] [Fintype B]
  [DecidableEq ι] [DecidableEq X] [DecidableEq B]
  {v : ι → Ω → X} {π ρ : Ω → ℝ} {T : Finset ι} {u : B → Finset ι} {g : ι → ℝ}

/-- Weights at a single input column, after summing the relevant rows and
maximising over input cells, along with the within-block estimate. -/
structure Columns (v : ι → Ω → X) (π : Ω → ℝ) (u : B → Finset ι) (g : ι → ℝ) where
  C : ℝ
  W : B → ℝ
  nonneg : ∀ b, 0 ≤ W b
  small : ∀ τ, Supported τ π → (∑ x, τ x = 1) → ∀ b,
    residual v τ π (u b) ≤ C * ∑ j ∈ u b, residual v τ π {j}
  dom : ∀ b, ∀ j ∈ u b, C * W b ≤ g j

/-- A regular collection, conditional on its exterior. -/
theorem bridge_regular (part : Partition.Valid T u)
    (cols : ∀ y, 0 < marginal (outside v T) π y →
      Columns v (given (outside v T) π y) u g)
    (bound : ∀ y hy τ, Supported τ (given (outside v T) π y) → (∑ x, τ x = 1) →
      kl τ (given (outside v T) π y) ≤ ∑ b, (cols y hy).W b *
        residual (Partition.obs v u) τ (given (outside v T) π y) {b}) :
    Regular v π T g := by
  intro y hy τ hτ hn
  let c := cols y hy
  exact (bound y hy τ hτ hn).trans (Partition.transfer part
    (Partition.fixed_given v π T y) hτ c.W g c.nonneg (c.small τ hτ hn) c.dom)

/-- The first marginal revealed in the chain rule at a singleton block
is precisely the marginal of its unique individual site. -/
theorem singleton_drop (h : Supported ρ π) (heq : ∑ x, ρ x = ∑ x, π x)
    (v : ι → Ω → X) {i : ι} (k : B) (hk : u k = {i}) :
    residual (Partition.obs v u) ρ π univ -
      residual (Partition.obs v u) ρ π (univ.erase k) =
      kl (marginal (v i) ρ) (marginal (v i) π) := by
  let f := outside (Partition.obs v u) (univ.erase k)
  have hf (x y : Ω) : f x = f y ↔ v i x = v i y := by
    simp only [f, Partition.outside_iff, mem_erase, mem_univ, and_true, not_not]
    simp [Partition.obs_iff, hk]
  have hc := kl_chain h f
  rw [kl_same_fibres h f (v i) hf] at hc
  rw [residual_full h _ heq]
  change kl ρ π - kl ρ (refresh f ρ π) = _
  linarith only [hc]

/-- A separate exceptional row is charged to all regular sites and its
single exceptional site in the enlarged collection. -/
theorem bridge_exceptional {i : ι} (part : Partition.Valid (insert i T) u)
    (k : B) (hk : u k = {i})
    (cols : ∀ y, 0 < marginal (outside v (insert i T)) π y →
      Columns v (given (outside v (insert i T)) π y) u g)
    (bound : ∀ y hy τ, Supported τ (given (outside v (insert i T)) π y) →
      (∑ x, τ x = 1) →
      residual (Partition.obs v u) τ (given (outside v (insert i T)) π y) univ -
      residual (Partition.obs v u) τ (given (outside v (insert i T)) π y) (univ.erase k) ≤
        ∑ b, (cols y hy).W b *
          residual (Partition.obs v u) τ (given (outside v (insert i T)) π y) {b}) :
    Exceptional v π T i g := by
  intro y hy τ hτ hn
  let c := cols y hy
  rw [← singleton_drop hτ (hn.trans (given_sum _ _ hy).symm) v k hk]
  exact (bound y hy τ hτ hn).trans (Partition.transfer part
    (Partition.fixed_given v π (insert i T) y) hτ c.W g c.nonneg (c.small τ hτ hn) c.dom)

end Global
