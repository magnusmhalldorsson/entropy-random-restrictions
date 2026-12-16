import Bridge
import SmallTests

/-!
# From reference-law tests on blocks to the general criterion

Check is a predicate on block observations, a reference distribution, the
selected output rows and a vector of column bounds. Sound isolates precisely
the implications needed from the local comparison. The global theorem then
uses only feasible exterior tests, retention and per-site column budgets.
-/
noncomputable section
namespace Criterion
open EntropyBridge Finset

/-- Each tested collection has its own finite index type and observations.
The common alphabet records partial assignments to the original sites. -/
abbrev CheckType (Ω ι X : Type) :=
  ∀ {B : Type} [Fintype B] [DecidableEq B], (B → Ω → ι → Option X) →
    (Ω → ℝ) → Finset B → (B → ℝ) → Prop

variable {Ω ι X B : Type} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] [Fintype B] [DecidableEq B]

structure Sound (Check : CheckType Ω ι X) : Prop where
  nonneg : ∀ {B : Type} [Fintype B] [DecidableEq B]
      {w : B → Ω → ι → Option X} {π : Ω → ℝ} {R : Finset B} {W : B → ℝ},
    Check w π R W → (∀ x, 0 ≤ π x) → (∑ x, π x = 1) → ∀ b, 0 ≤ W b
  diagonal : ∀ {B : Type} [Fintype B] [DecidableEq B]
      {w : B → Ω → ι → Option X} {π : Ω → ℝ} {R : Finset B} {W : B → ℝ},
    Check w π R W → (∀ x, 0 ≤ π x) → (∑ x, π x = 1) → ∀ b ∈ R, 1 ≤ W b
  joint : ∀ {B : Type} [Fintype B] [DecidableEq B]
      {w : B → Ω → ι → Option X} {π ρ : Ω → ℝ} {W : B → ℝ},
    Check w π univ W → (∑ x, π x = 1) →
    (∀ x y, 0 < π x → 0 < π y → (∀ b, w b x = w b y) → x = y) →
    Supported ρ π → (∑ x, ρ x = 1) →
      kl ρ π ≤ ∑ b, W b * residual w ρ π {b}
  drop : ∀ {B : Type} [Fintype B] [DecidableEq B]
      {w : B → Ω → ι → Option X} {π ρ : Ω → ℝ} {k : B} {W : B → ℝ},
    Check w π {k} W → (∑ x, π x = 1) →
    (∀ x y, 0 < π x → 0 < π y → (∀ b, w b x = w b y) → x = y) →
    Supported ρ π → (∑ x, ρ x = 1) →
      residual w ρ π univ - residual w ρ π (univ.erase k) ≤
        ∑ b, W b * residual w ρ π {b}

/-- Reference tests on one feasible exterior. C is the common within-block
bound, and W controls the selected rows at each input block. The same site
charges g must dominate the products C times W on every exterior. -/
def Witness (Check : CheckType Ω ι X) (v : ι → Ω → X) (ν : Ω → ℝ)
    (u : B → Finset ι) (R : Finset B) (g : ι → ℝ) : Prop :=
  ∃ (C : ℝ) (W : B → ℝ), 1 ≤ C ∧ Check (Partition.obs v u) ν R W ∧
    (∀ b, SmallTests.Block v ν (u b) C) ∧ (∀ b, ∀ j ∈ u b, C * W b ≤ g j)

/-- Every feasible pinning of the exterior is tested separately. -/
def Collection (Check : CheckType Ω ι X) (v : ι → Ω → X) (π : Ω → ℝ)
    (T : Finset ι) (u : B → Finset ι) (R : Finset B) (g : ι → ℝ) : Prop :=
  ∀ y, 0 < marginal (outside v T) π y →
    Witness Check v (given (outside v T) π y) u R g

/-- The partition of a regular collection is fixed before observing its exterior. -/
inductive Regular (Check : CheckType Ω ι X) (v : ι → Ω → X) (π : Ω → ℝ)
    (T : Finset ι) (g : ι → ℝ) : Prop where
  | tested {B : Type} [Fintype B] [DecidableEq B] (u : B → Finset ι)
      (part : Partition.Valid T u) (cols : Collection Check v π T u univ g)

/-- Each exceptional row permits a separate partition of the regular sites.
The original common partition is a special case. -/
inductive Exceptional (Check : CheckType Ω ι X) (v : ι → Ω → X) (π : Ω → ℝ)
    (T : Finset ι) (i : ι) (a : ι → ℝ) : Prop where
  | tested {B : Type} [Fintype B] [DecidableEq B] (u : B → Finset ι)
      (part : Partition.Valid (insert i T) u) (k : B) (hk : u k = {i})
      (cols : Collection Check v π (insert i T) u {k} a)

/-- The tests on a pinned law. The only competitor-dependent hypothesis
is retention. All other checks concern the reference distribution. -/
structure Test (Check : CheckType Ω ι X) (v : ι → Ω → X)
    (S : Finset ι) (π : Ω → ℝ) (θ γ Bstar : ℝ) where
  w : Finset ι → ℝ
  T : Finset ι → Finset ι
  g : Finset ι → ι → ℝ
  a : Finset ι → ι → ι → ℝ
  nonneg : ∀ U, 0 ≤ w U
  normal : ∑ U, w U = 1
  support : ∀ U, 0 < w U → U ⊆ S
  subset : ∀ U, 0 < w U → T U ⊆ U
  regular_budget : ∀ j ∈ S, ∑ U, w U * Global.goodCharge (T U) (g U) j ≤ Bstar
  exceptional_budget : ∀ j ∈ S, ∑ U, w U * Global.badCharge U (T U) (a U) j ≤ γ * θ
  retention : ∀ ρ, Supported ρ π → (∑ x, ρ x) = 1 →
    θ * kl ρ π ≤ ∑ U, w U * residual v ρ π U
  regular : ∀ U, 0 < w U → Regular Check v π (T U) (g U)
  exceptional : ∀ U, 0 < w U → ∀ i ∈ U \ T U, Exceptional Check v π (T U) i (a U i)

variable {Check : CheckType Ω ι X} {v : ι → Ω → X} {π : Ω → ℝ}
  {u : B → Finset ι} {T S : Finset ι} {R : Finset B} {g : ι → ℝ}
  {i : ι} {θ γ Bstar : ℝ}

theorem tested_columns (sound : Sound Check) (hπ : ∀ x, 0 ≤ π x)
    (cols : Collection Check v π T u R g) :
    ∃ c : ∀ y, 0 < marginal (outside v T) π y →
      Global.Columns v (given (outside v T) π y) u g,
      ∀ y hy, Check (Partition.obs v u) (given (outside v T) π y) R (c y hy).W := by
  have one (y) (hy : 0 < marginal (outside v T) π y) :
      ∃ c : Global.Columns v (given (outside v T) π y) u g,
        Check (Partition.obs v u) (given (outside v T) π y) R c.W := by
    obtain ⟨C, W, _, ht, hb, hd⟩ := cols y hy
    have hp : Global.Pin v π T (given (outside v T) π y) := ⟨y, hy, rfl⟩
    exact ⟨⟨C, W, sound.nonneg ht (Global.pin_nonneg hπ hp) (Global.pin_norm hp),
      fun _ h _ b => (hb b).bound h, hd⟩, ht⟩
  choose c hc using one
  exact ⟨c, hc⟩

theorem regular_row (sound : Sound Check)
    (hv : ∀ x y, (∀ j, v j x = v j y) → x = y)
    (hπ : ∀ x, 0 ≤ π x) (ht : Regular Check v π T g) : Global.Regular v π T g := by
  cases ht with
  | tested u part cols =>
    obtain ⟨c, hc⟩ := tested_columns sound hπ cols
    apply Global.bridge_regular part c
    intro y hy τ h hn
    exact sound.joint (hc y hy) (given_sum _ _ hy)
      (Partition.injective part (Partition.fixed_given v π T y) hv) h hn

theorem exceptional_row (sound : Sound Check)
    (hv : ∀ x y, (∀ j, v j x = v j y) → x = y)
    (hπ : ∀ x, 0 ≤ π x) (ht : Exceptional Check v π T i g) :
    Global.Exceptional v π T i g := by
  cases ht with
  | tested u part k hk cols =>
    obtain ⟨c, hc⟩ := tested_columns sound hπ cols
    apply Global.bridge_exceptional part k hk c
    intro y hy τ h hn
    exact sound.drop (hc y hy) (given_sum _ _ hy)
      (Partition.injective part (Partition.fixed_given v π _ y) hv) h hn

/-- Nonnegative site charges and the diagonal lower bound follow from
the local comparison on any feasible exterior. Existence of one such
exterior is a consequence of normalisation. -/
theorem exceptional_charges (sound : Sound Check)
    (hπ : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (ht : Exceptional Check v π T i g) :
    (∀ j ∈ insert i T, 0 ≤ g j) ∧ 1 ≤ g i := by
  let U := insert i T
  obtain ⟨y, hy⟩ : ∃ y, 0 < marginal (outside v U) π y := by
    by_contra! h
    have hn' := sum_nonpos (s := univ) fun y _ => h y
    rw [marginal_sum, hn] at hn'
    exact not_le_of_gt zero_lt_one hn'
  have hp : Global.Pin v π U (given (outside v U) π y) := ⟨y, hy, rfl⟩
  cases ht with
  | tested u part k hk cols =>
    obtain ⟨C, W, hC, hc, _, hd⟩ := cols y hy
    have hw := sound.nonneg hc (Global.pin_nonneg hπ hp) (Global.pin_norm hp)
    have hdiag := sound.diagonal hc (Global.pin_nonneg hπ hp) (Global.pin_norm hp)
      k (mem_singleton_self _)
    constructor
    · intro j hj
      obtain ⟨b, hb⟩ := (part.cover j).mp hj
      exact (mul_nonneg (zero_le_one.trans hC) (hw b)).trans (hd b j hb)
    · exact (one_le_mul_of_one_le_of_one_le hC hdiag).trans
        (hd k i (by rw [hk]; exact mem_singleton_self _))

def toRows (sound : Sound Check)
    (hv : ∀ x y, (∀ j, v j x = v j y) → x = y)
    (hπ : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (t : Test Check v S π θ γ Bstar) :
    Global.RowTest v S π θ γ Bstar where
  w := t.w
  T := t.T
  g := t.g
  a := t.a
  nonneg := t.nonneg
  support := t.support
  subset := t.subset
  charge U hu i hi := (exceptional_charges sound hπ hn (t.exceptional U hu i hi)).1
  diagonal hu i hi := (exceptional_charges sound hπ hn (t.exceptional S hu i hi)).2
  regular_budget := t.regular_budget
  exceptional_budget := t.exceptional_budget
  retention := t.retention
  regular U hu := regular_row sound hv hπ (t.regular U hu)
  exceptional U hu i hi := exceptional_row sound hv hπ (t.exceptional U hu i hi)

/-- The random restriction theorem for any sound test of the selected
block rows. Normalisation of the original law is only needed when applying
this to the unpinned law itself via pin_root. -/
theorem tensorisation (Check : CheckType Ω ι X) (sound : Sound Check)
    (v : ι → Ω → X) (μ : Ω → ℝ)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y) (hμ : ∀ x, 0 ≤ μ x)
    (hθ : 0 < θ) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ Bstar)
    (tests : ∀ S π, Global.Pin v μ S π → Test Check v S π θ γ Bstar) :
    ∀ S π, Global.Pin v μ S π → Global.AT v S π (max 1 (Bstar / ((1 - γ) * θ))) :=
  Global.row_tensorisation v μ hθ hγ hγ' hB
    (fun S π hp => toRows sound hv (Global.pin_nonneg hμ hp)
      (Global.pin_norm hp) (tests S π hp))

end Criterion
