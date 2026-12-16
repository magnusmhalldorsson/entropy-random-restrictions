import GibbsEdge
import Deletion
import Mixing
import Mutual

/-! Testing a projected entropy inequality at a reciprocating pair.
The observations at the two sites need not be binary. -/
noncomputable section
namespace PairProjection

open Real EntropyBridge Finset

variable {Ω V A : Type} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- The same coefficients must work for all competitors. -/
def Projection (μ : Ω → ℝ) (v : V → Ω → A) (r : V → ℝ) : Prop :=
  ∀ ρ, Supported ρ μ → ∑ x, ρ x = 1 →
    ∑ i, r i * kl (marginal (v i) ρ) (marginal (v i) μ) ≤ kl ρ μ

def event (f g : Ω → A) (a b : A) : Finset Ω :=
  univ.filter fun x => f x = a ∧ g x = b

def mass (μ : Ω → ℝ) (s : Finset Ω) := ∑ x ∈ s, μ x

def conditional (μ : Ω → ℝ) (s : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ s then μ x / mass μ s else 0

theorem conditional_sum {μ : Ω → ℝ} {s : Finset Ω} (hs : 0 < mass μ s) :
    ∑ x, conditional μ s x = 1 := by
  unfold conditional
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hs.ne'

omit [Fintype Ω] in
theorem conditional_supported {μ : Ω → ℝ} (h : ∀ x, 0 ≤ μ x)
    {s : Finset Ω} (hs : 0 < mass μ s) : Supported (conditional μ s) μ := by
  refine ⟨fun x => ?_, h, fun x hx => ?_⟩
  · unfold conditional
    split
    · exact div_nonneg (h x) hs.le
    · exact le_rfl
  · rcases (h x).eq_or_lt with he | he
    · simp [conditional, ← he] at hx
    · exact he

theorem conditional_cost {μ : Ω → ℝ} {s : Finset Ω} (hs : 0 < mass μ s) :
    kl (conditional μ s) μ = -log (mass μ s) := by
  rw [← Mutual.conditional_kl s μ hs rfl]
  unfold kl
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (fun i _ hi => by simp [conditional, hi])]
  exact Finset.sum_congr rfl fun i hi => by simp [conditional, hi]

omit [Fintype A] in
theorem forced {μ : Ω → ℝ} {s : Finset Ω} (hs : 0 < mass μ s)
    {f : Ω → A} {a : A} (hf : ∀ x ∈ s, f x = a) :
    marginal f (conditional μ s) = Mixing.point a := by
  funext b
  unfold marginal
  rw [Finset.sum_filter]
  by_cases hb : b = a
  · subst b
    rw [show Mixing.point a a = 1 by simp [Mixing.point], ← conditional_sum hs]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [hf i hi]
    · simp [conditional, hi]
  · rw [show Mixing.point a b = 0 by simp [Mixing.point, hb]]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · simp [hf i hi, Ne.symm hb]
    · simp [conditional, hi]

/-- A finite-law version of the two-site projection test. -/
theorem pair_projection {μ : Ω → ℝ} {v : V → Ω → A} {r : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hr : ∀ i, 0 ≤ r i) (hp : Projection μ v r) {i j : V} (hne : i ≠ j)
    (a b : A) (he : 0 < mass μ (event (v i) (v j) a b)) :
    r i * (-log (marginal (v i) μ a)) + r j * (-log (marginal (v j) μ b))
      ≤ -log (mass μ (event (v i) (v j) a b)) := by
  let s := event (v i) (v j) a b
  let ρ := conditional μ s
  have hs : Supported ρ μ := conditional_supported hμ he
  have hρ : ∑ x, ρ x = 1 := conditional_sum he
  let d (k : V) := kl (marginal (v k) ρ) (marginal (v k) μ)
  have hd (k : V) : 0 ≤ d k := kl_nonneg (hs.map (v k)) (by
    rw [marginal_sum, marginal_sum, hρ, h1])
  have hbound : ∑ k ∈ ({i,j} : Finset V), r k * d k ≤ kl ρ μ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => mul_nonneg (hr k) (hd k))).trans (hp ρ hs hρ)
  have hi : marginal (v i) ρ = Mixing.point a :=
    forced he (fun _ hx => (Finset.mem_filter.mp hx).2.1)
  have hj : marginal (v j) ρ = Mixing.point b :=
    forced he (fun _ hx => (Finset.mem_filter.mp hx).2.2)
  rw [Finset.sum_pair hne] at hbound
  unfold d at hbound
  rw [hi, hj, Mixing.point_kl, Mixing.point_kl] at hbound
  exact hbound.trans_eq (conditional_cost he)


/-- A local test can be witnessed by any finite Gibbs law and a projection
that holds for every competitor of that law. The two observations identify
the choices i → j and j → i respectively. -/
inductive GibbsTest (B : ℝ) : ℝ → ℝ → Prop where
  | witnessed {Ω V A : Type} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
      [Fintype A] [DecidableEq A]
      (μ : GibbsEdge.Law Ω V B (Mutual.reward B))
      (v : V → Ω → A) (r : V → ℝ) (hr : ∀ i, 0 ≤ r i) (hp : Projection μ.w v r)
      (i j : V) (hij : j ∈ μ.N i) (a b : A)
      (hi : ∀ x, μ.X i j x = if v i x = a then 1 else 0)
      (hj : ∀ x, μ.X j i x = if v j x = b then 1 else 0) :
      GibbsTest B (r i) (r j)

/-- Here the edge cap is derived by actually applying the universal projection
inequality to the reference law conditioned on the reciprocal event. -/
theorem gibbs_cap {B s t : ℝ} (hB : 1001 ≤ B) (htest : GibbsTest B s t) :
    s + t ≤ 2 / (1 + Mutual.edgeExponent B) := by
  cases htest with
  | witnessed μ v r hr hp i j hij a b hi hj =>
    let R := Mutual.reward B
    let c := R/B
    obtain ⟨hR, hc⟩ := Mutual.reward_properties hB
    have hb : 0 < B := by linarith
    have hR' : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hsmall : c < 1/100 := Mutual.cubic_cutoff (by linarith) hR hc
    have hs : 2*R ≤ B := by linarith only [(div_lt_iff₀ hb).mp hsmall, hb]
    have hne : i ≠ j := by
      intro h
      subst j
      exact μ.simple i hij
    have hpi : marginal (v i) μ.w a = μ.p i j := by
      unfold marginal GibbsEdge.Law.p
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : v i x = a <;> simp [hi, h]
    have hpj : marginal (v j) μ.w b = μ.p j i := by
      unfold marginal GibbsEdge.Law.p
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : v j x = b <;> simp [hj, h]
    have heq : mass μ.w (event (v i) (v j) a b) = μ.e i j := by
      unfold mass event GibbsEdge.Law.e
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases u : v i x = a <;> by_cases w : v j x = b <;> simp [hi, hj, u, w]
    obtain ⟨hmi, hmj, he⟩ := GibbsEdge.edge_bounds μ hB hR hc hij
    change R / B^2 * (1 - 5*c) ≤ μ.e i j at he
    rw [div_mul_eq_mul_div] at he
    have he0 : 0 < μ.e i j :=
      lt_of_lt_of_le (div_pos (mul_pos hR' (by linarith)) (sq_pos_of_pos hb)) he
    have hproj := pair_projection μ.nonneg μ.total hr hp hne a b (heq.symm ▸ he0)
    rw [hpi, hpj, heq] at hproj
    have hlow : 0 < 1 - 2*(Mutual.reward B / B) := by
      change 0 < 1 - 2*c
      linarith
    have hp0 : 0 < μ.p i j := pos_of_mul_pos_right
      (hlow.trans_le (μ.p_lower hb hR hs hij)) hb.le
    have hq0 : 0 < μ.p j i := pos_of_mul_pos_right
      (hlow.trans_le (μ.p_lower hb hR hs (μ.symm i j hij))) hb.le
    have hbr : B - Mutual.reward B = B * (1 - c) := by
      change B - R = B * (1 - R / B)
      field_simp
    rw [hbr] at hmi hmj
    have hc1 : c < 1 := by linarith
    have hli := Mutual.marginal_cost hb hc1 hp0 hmi
    have hlj := Mutual.marginal_cost hb hc1 hq0 hmj
    have hd := Mutual.event_cost hb hR' hsmall he
    let L := log B + log (1 - c)
    let U := 2 * log B - log R - log (1 - 5 * c)
    obtain ⟨hl, hu, _, _, _⟩ :=
      Mutual.exponent_bound (L := L) (U := U) (by linarith) hc
        (div_nonneg hR'.le hb.le) hsmall rfl rfl
    change r i + r j ≤ 2 / (1 + (2 * L / U - 1))
    have hcost : (r i + r j) * L ≤ U := by
      dsimp [L, U]
      linarith only [mul_le_mul_of_nonneg_left hli (hr i),
        mul_le_mul_of_nonneg_left hlj (hr j), hproj, hd]
    have hfrac : 2 / (1 + (2 * L / U - 1)) = U / L := by
      rw [show 1 + (2 * L / U - 1) = 2 * L / U by ring]
      field_simp
    rw [hfrac]
    exact (le_div_iff₀ hl).2 hcost

/-- Finite fifth-power bound via the Gibbs identities. The tree is an input,
including the aggregate cost inequality at each deletion. -/
theorem gibbs_lower {B m n h W : ℝ} (hB : 1001 ≤ B) (hm : 1 ≤ m)
    (hn : 0 < n) (hh : 0 < h) (hsize : n/h ≤ B)
    (tree : Deletion.Tree (GibbsTest B) m n h W) :
    (n/h) ^ (1/5 : ℝ) / (3 * exp (11/10) * m) ≤ W/n := by
  have cert : Deletion.Certificate (Mutual.edgeExponent B) m n h W :=
    tree.toCertificate (fun _ _ _ _ test => gibbs_cap hB test)
  obtain ⟨hb, hb1⟩ := Mutual.exponent_range hB
  exact Mutual.fifth_power hB (div_pos hn hh) hsize hm
    (Deletion.average_lower hb hb1 hm hn hh cert)

end PairProjection
