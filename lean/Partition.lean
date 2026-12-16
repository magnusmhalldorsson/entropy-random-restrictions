import EntropyBridge

/-!
# Relating a partition of free sites to the individual sites

A block symbol records the values in that block. The reference distribution
is concentrated on a single assignment off the free set. Agreement on the
support is all that is needed for the conditional laws. Thus the same state
space can be used before and after every pinning.
-/
noncomputable section
namespace Partition
open EntropyBridge Finset

variable {Ω ι X B : Type*} {ρ π : Ω → ℝ} {T : Finset ι}
  {u : B → Finset ι} {v : ι → Ω → X}

/-- Disjoint blocks exhausting the free set. Empty blocks are harmless. -/
structure Valid (T : Finset ι) (u : B → Finset ι) : Prop where
  cover : ∀ i, i ∈ T ↔ ∃ b, i ∈ u b
  unique : ∀ b c i, i ∈ u b → i ∈ u c → b = c

theorem Valid.subset (p : Valid T u) (b : B) : u b ⊆ T :=
  fun i hi => (p.cover i).mpr ⟨b, hi⟩

theorem Valid.index (p : Valid T u) (b c : B) (i : ι) (hi : i ∈ u c) :
    i ∈ u b ↔ c = b :=
  ⟨p.unique c b i hi, fun e => e ▸ hi⟩

theorem Valid.sum [Fintype B] [DecidableEq ι] (p : Valid T u) (f : ι → ℝ) :
    ∑ i ∈ T, f i = ∑ b, ∑ i ∈ u b, f i := by
  have he : T = univ.biUnion u := by
    ext i
    simp [p.cover]
  rw [he]
  exact sum_biUnion fun b _ c _ hbc =>
    disjoint_left.mpr fun i hi hj => hbc (p.unique b c i hi hj)

theorem same_refresh [Fintype Ω] {I J : Type*} [DecidableEq I] [DecidableEq J]
    (h : Supported ρ π) (f : Ω → I) (g : Ω → J)
    (he : ∀ x y, 0 < π x → 0 < π y → (f x = f y ↔ g x = g y)) :
    refresh f ρ π = refresh g ρ π := by
  funext x
  rcases (h.right x).eq_or_lt with hx | hx
  · simp [refresh, ← hx]
  have eq (r : Ω → ℝ) (hr : ∀ z, 0 ≤ r z) (hs : ∀ z, 0 < r z → 0 < π z) :
      marginal f r (f x) = marginal g r (g x) := by
    unfold marginal
    rw [sum_filter, sum_filter]
    apply sum_congr rfl
    intro y _
    rcases (hr y).eq_or_lt with hy | hy
    · simp [← hy]
    · simp only [he y x (hs y hy) hx]
  unfold refresh
  rw [eq ρ h.left h.support, eq π h.right (fun _ a => a)]

variable [DecidableEq ι]

def Fixed (v : ι → Ω → X) (π : Ω → ℝ) (T : Finset ι) : Prop :=
  ∀ x y, 0 < π x → 0 < π y → outside v T x = outside v T y

theorem outside_iff (v : ι → Ω → X) (U : Finset ι) (x y : Ω) :
    outside v U x = outside v U y ↔ ∀ i, i ∉ U → v i x = v i y := by
  constructor
  · intro h i hi
    simpa [outside, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ U
    · simp [outside, hi]
    · simp [outside, hi, h i hi]

variable [Fintype ι]

/-- Each block observation is the restriction of an assignment to that block. -/
def obs (v : ι → Ω → X) (u : B → Finset ι) (b : B) : Ω → ι → Option X :=
  outside v (u b)ᶜ

theorem obs_iff (v : ι → Ω → X) (u : B → Finset ι) (b : B) (x y : Ω) :
    obs v u b x = obs v u b y ↔ ∀ i ∈ u b, v i x = v i y := by
  simp only [obs, outside_iff, mem_compl, not_not]

theorem injective (part : Valid T u) (fix : Fixed v π T)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y) :
    ∀ x y, 0 < π x → 0 < π y → (∀ b, obs v u b x = obs v u b y) → x = y := by
  intro x y hx hy h
  apply hv
  intro i
  by_cases hi : i ∈ T
  · obtain ⟨b, hb⟩ := (part.cover i).mp hi
    exact (obs_iff v u b x y).mp (h b) i hb
  · exact (outside_iff v T x y).mp (fix x y hx hy) i hi

variable [DecidableEq B] [Fintype B] [Fintype Ω] [DecidableEq X]

/-- Any union of blocks can be treated as a set of individual free sites. -/
theorem residual_eq (part : Valid T u) (fix : Fixed v π T) (h : Supported ρ π)
    (S : Finset B) (U : Finset ι)
    (hs : ∀ b, ∀ i ∈ u b, i ∈ U ↔ b ∈ S) :
    residual (obs v u) ρ π S = residual v ρ π U := by
  suffices hh : refresh (outside (obs v u) S) ρ π = refresh (outside v U) ρ π by
    unfold EntropyBridge.residual
    rw [hh]
  apply same_refresh h
  intro x y hx hy
  simp only [outside_iff, obs_iff]
  constructor
  · intro hx' i hi
    by_cases hit : i ∈ T
    · obtain ⟨b, hb⟩ := (part.cover i).mp hit
      exact hx' b (mt (hs b i hb).mpr hi) i hb
    · exact (outside_iff v T x y).mp (fix x y hx hy) i hit
  · intro hx' b hb i hi
    exact hx' i (mt (hs b i hi).mp hb)

theorem single (part : Valid T u) (fix : Fixed v π T) (h : Supported ρ π) (b : B) :
    residual (obs v u) ρ π {b} = residual v ρ π (u b) := by
  apply residual_eq part fix h
  intro c i hi
  rw [mem_singleton, part.index b c i hi]

theorem full (part : Valid T u) (fix : Fixed v π T) (h : Supported ρ π) :
    residual (obs v u) ρ π univ = residual v ρ π T :=
  residual_eq part fix h _ _ fun b _ hi =>
    iff_of_true (part.subset b hi) (mem_univ _)

theorem erase (part : Valid T u) (fix : Fixed v π T) (h : Supported ρ π) (b : B) :
    residual (obs v u) ρ π (univ.erase b) = residual v ρ π (T \ u b) := by
  apply residual_eq part fix h
  intro c i hi
  simp only [mem_sdiff, part.subset c hi, true_and, mem_erase, mem_univ, and_true,
    part.index b c i hi]

theorem drop (part : Valid T u) (fix : Fixed v π T) (h : Supported ρ π) (b : B) :
    residual (obs v u) ρ π univ - residual (obs v u) ρ π (univ.erase b) =
      residual v ρ π T - residual v ρ π (T \ u b) := by
  rw [full part fix h, erase part fix h]

/-- Apply the block estimate after summing the weights within each input
column, and distribute the resulting site estimates once each. -/
theorem transfer [Fintype X] (part : Valid T u) (fix : Fixed v π T) (h : Supported ρ π)
    {C : ℝ} (W : B → ℝ) (g : ι → ℝ) (hw : ∀ b, 0 ≤ W b)
    (small : ∀ b, residual v ρ π (u b) ≤ C * ∑ i ∈ u b, residual v ρ π {i})
    (dom : ∀ b, ∀ i ∈ u b, C * W b ≤ g i) :
    ∑ b, W b * residual (obs v u) ρ π {b} ≤ ∑ i ∈ T, g i * residual v ρ π {i} := by
  rw [part.sum]
  refine sum_le_sum fun b _ => ?_
  rw [single part fix h b]
  refine (mul_le_mul_of_nonneg_left (small b) (hw b)).trans ?_
  rw [← mul_assoc, mul_comm (W b) C, mul_sum]
  apply sum_le_sum
  intro i hi
  refine mul_le_mul_of_nonneg_right (dom b i hi) ?_
  apply kl_nonneg (h.refresh_right (outside v {i}))
  rw [← marginal_sum (outside v {i}) ρ,
    ← marginal_sum (outside v {i}) (refresh _ ρ π), marginal_refresh h]

omit [DecidableEq B] [Fintype B] in
/-- Conditioning on an exterior makes that exterior fixed on the support. -/
theorem fixed_given (v : ι → Ω → X) (π : Ω → ℝ) (T : Finset ι) (z : ι → Option X) :
    Fixed v (given (outside v T) π z) T := by
  have same (x : Ω) (hx : 0 < given (outside v T) π z x) : outside v T x = z := by
    by_contra h
    simp [given, h] at hx
  exact fun x y hx hy => (same x hx).trans (same y hy).symm

end Partition
