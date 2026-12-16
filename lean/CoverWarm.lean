import CoverLaw
import CoverMixing

/-!
# Warming up a heat-bath chain by a covering schedule

For any target pattern on S, work backwards through the last update.
If its site is in S, the amplification inequality pays one factor K and
removes that site from the pattern. Otherwise the probability is unchanged.
This proof works on a finite support with forbidden assignments.
-/
noncomputable section
namespace CoverWarm
open EntropyBridge CoverMixing Finset

variable {Ω I A : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq A]
variable {n : ℕ} {μ ρ : Ω → ℝ} {K : ℝ} {f : Fin n → Ω → I} {v : Fin n → Ω → A}

def restrict (v : Fin n → Ω → A) (S : Finset (Fin n)) (y : Ω) (π : Ω → ℝ) (x : Ω) : ℝ :=
  if ∀ k ∈ S, v k x = v k y then π x else 0

def mass (v : Fin n → Ω → A) (S : Finset (Fin n)) (y : Ω) (π : Ω → ℝ) : ℝ :=
  ∑ x, restrict v S y π x

/-- Equality of exterior observations implies agreement off the updated site. -/
def Exterior (f : Fin n → Ω → I) (v : Fin n → Ω → A) : Prop :=
  ∀ i x y, f i x = f i y → ∀ k, k ≠ i → v k x = v k y

/-- On every exterior fibre, after pins S agree with y, the probability of
the target value at i is at most K times its probability given S alone.
The fibre mass is multiplied out, so null or inconsistent fibres cause no issue. -/
def Amplification (f : Fin n → Ω → I) (v : Fin n → Ω → A) (μ : Ω → ℝ) (K : ℝ) : Prop :=
  ∀ (i : Fin n) (S : Finset (Fin n)), i ∉ S → ∀ y z,
    marginal (f i) (restrict v (insert i S) y μ) z ≤
      (K * (mass v (insert i S) y μ / mass v S y μ)) *
        marginal (f i) (restrict v S y μ) z

omit [Fintype I] in
theorem fibre (f : Ω → I) (v : Fin n → Ω → A) (S : Finset (Fin n)) (y : Ω)
    (ρ μ : Ω → ℝ) (z : I) :
    marginal f (restrict v S y (refresh f ρ μ)) z =
      marginal f (restrict v S y μ) z * (marginal f ρ z / marginal f μ z) := by
  unfold marginal
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  simp only [restrict, refresh, (mem_filter.mp hx).2]
  split <;> simp [marginal]

omit [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq A] in
theorem pattern_constant (he : Exterior f v) {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (y x x' : Ω) (h : f i x = f i x') (hx : ∀ k ∈ S, v k x' = v k y) :
    ∀ k ∈ S, v k x = v k y := by
  intro k hk
  have hki : k ≠ i := fun e => hi (e ▸ hk)
  exact (he i x x' h k hki).trans (hx k hk)

omit [Fintype I] in
theorem fibre_pattern (he : Exterior f v) {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) (y : Ω) (π : Ω → ℝ) (z : I) :
    marginal (f i) (restrict v S y π) z =
      (if ∃ x, f i x = z ∧ ∀ k ∈ S, v k x = v k y then marginal (f i) π z else 0) := by
  split
  · next h =>
      obtain ⟨x', hx', hx⟩ := h
      apply sum_congr rfl
      intro x e
      exact if_pos (pattern_constant he hi y x x' ((mem_filter.mp e).2.trans hx'.symm) hx)
  · next h =>
      apply sum_eq_zero
      intro x e
      exact if_neg (fun hx => h ⟨x, (mem_filter.mp e).2, hx⟩)

theorem preserve (he : Exterior f v) (h : Supported ρ μ)
    {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (y : Ω) :
    mass v S y (refresh (f i) ρ μ) = mass v S y ρ := by
  unfold mass
  rw [← marginal_sum (f i), ← marginal_sum (f i) (restrict v S y ρ)]
  apply sum_congr rfl
  intro z _
  rw [fibre_pattern he hi, fibre_pattern he hi, marginal_refresh h]

theorem insert_bound (he : Exterior f v) (ha : Amplification f v μ K)
    (h : Supported ρ μ) {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (y : Ω) :
    mass v (insert i S) y (refresh (f i) ρ μ) ≤
      K * (mass v (insert i S) y μ / mass v S y μ) * mass v S y ρ := by
  rw [← preserve he h hi y]
  unfold mass
  rw [← marginal_sum (f i), ← marginal_sum (f i) (restrict v S y (refresh (f i) ρ μ)), mul_sum]
  apply sum_le_sum
  intro z _
  rw [fibre, fibre, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha i S hi y z)
    (div_nonneg ((h.map (f i)).left z) ((h.map (f i)).right z))

omit [Fintype I] in
theorem schedule_append (f : Fin n → Ω → I) (μ ρ : Ω → ℝ) (l t : List (Fin n)) :
    follow f μ ρ (l ++ t) = follow f μ (follow f μ ρ l) t := by
  induction l generalizing ρ with
  | nil => rfl
  | cons i l ih => simp [follow, ih]

omit [Fintype I] in
theorem schedule_support (h : Supported ρ μ) (f : Fin n → Ω → I) (l : List (Fin n)) :
    Supported (follow f μ ρ l) μ := by
  induction l generalizing ρ with
  | nil => exact h
  | cons i l ih => exact ih (h.refresh_left (f i))

theorem mass_nonneg (v : Fin n → Ω → A) (S : Finset (Fin n)) (y : Ω)
    (h : ∀ x, 0 ≤ μ x) : 0 ≤ mass v S y μ := by
  apply sum_nonneg
  intro x _
  unfold restrict
  split
  · exact h x
  · exact le_rfl

/-- Each specified site costs at most one factor K, irrespective of how
many times the schedule has visited it. -/
theorem visited (he : Exterior f v) (ha : Amplification f v μ K) (hk : 0 ≤ K)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (y : Ω) (l : List (Fin n)) (S : Finset (Fin n)) (hs : ∀ i ∈ S, i ∈ l) :
    mass v S y (follow f μ ρ l) ≤ K^S.card * mass v S y μ := by
  induction l using List.reverseRecOn generalizing S with
  | nil =>
    have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa using hs)
    simp [hS, mass, restrict, follow, hρ, hμ]
  | append_singleton l i ih =>
    rw [schedule_append]
    change mass v S y (refresh (f i) (follow f μ ρ l) μ) ≤ _
    have hl := schedule_support h f l
    have hprev (k) (hk : k ∈ S) (hne : k ≠ i) : k ∈ l := by
      simpa [hne] using hs k hk
    by_cases hi : i ∈ S
    · let T := S.erase i
      have hT : i ∉ T := Finset.notMem_erase i S
      have ht : ∀ k ∈ T, k ∈ l := fun k he =>
        hprev k (mem_erase.mp he).2 (mem_erase.mp he).1
      have had := insert_bound he ha hl hT y
      have hind := ih T ht
      have hS : insert i T = S := insert_erase hi
      rw [hS] at had
      have h1 := mass_nonneg v S y h.right
      have h2 := mass_nonneg v T y h.right
      have hcancel : mass v S y μ / mass v T y μ * mass v T y μ ≤ mass v S y μ := by
        by_cases hzero : mass v T y μ = 0
        · simpa [hzero] using h1
        · exact le_of_eq (div_mul_cancel₀ _ hzero)
      refine had.trans ((mul_le_mul_of_nonneg_left hind (mul_nonneg hk (div_nonneg h1 h2))).trans ?_)
      rw [← card_erase_add_one hi, pow_succ]
      calc
        _ = K^T.card * K * (mass v S y μ / mass v T y μ * mass v T y μ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcancel (mul_nonneg (pow_nonneg hk _) hk)
    · rw [preserve he hl hi]
      exact ih S (fun k hks => hprev k hks (fun e => hi (e ▸ hks)))

theorem full (v : Fin n → Ω → A) (hv : ∀ x y, (∀ k, v k x = v k y) → x = y)
    (y : Ω) (π : Ω → ℝ) : mass v univ y π = π y := by
  unfold mass
  rw [sum_eq_single y]
  · simp [restrict]
  · intro x _ hne
    exact if_neg (fun h => hne (hv x y fun k => h k (mem_univ k)))
  · simp

/-- Domination after every covering schedule from every supported start,
including when the reference distribution has forbidden states. -/
theorem covering (he : Exterior f v) (ha : Amplification f v μ K) (hk : 0 ≤ K)
    (hv : ∀ x y, (∀ k, v k x = v k y) → x = y)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (l : List (Fin n)) (hl : ∀ i, i ∈ l) (y : Ω) :
    follow f μ ρ l y ≤ K^n * μ y := by
  have hh := visited he ha hk h hρ hμ y l univ (fun i _ => hl i)
  simpa only [full v hv, Finset.card_univ, Fintype.card_fin] using hh

/-- Worst-start mixing under tensorisation and amplification. No lower
bound on a stationary atom is needed. t and s count individual updates. -/
theorem mixing {C ε : ℝ} {t s : ℕ} (hn : 0 < n) (hc : 0 < C)
    (hat : Mixing.Tensorises f μ C) (he : Exterior f v) (ha : Amplification f v μ K)
    (hk : 1 < K) (hv : ∀ x y, (∀ k, v k x = v k y) → x = y)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (heps : 0 < ε) (ht : (n : ℝ) * Real.log (2 * n / ε) ≤ (t : ℝ))
    (hs : C * n * (Real.log (n * Real.log K) + 2 * Real.log (2 / ε)) ≤ (s : ℝ)) :
    Mixing.tv (Mixing.run f μ ρ (t+s)) μ ≤ ε :=
  cover_mixing hn hc hat h hρ hμ hk
    (covering he ha (zero_le_one.trans hk.le) hv h hρ hμ) heps ht hs

end CoverWarm
