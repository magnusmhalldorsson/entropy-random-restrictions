import LiveRule

/-!
# Relating the entropy and divergence versions of the rule

These are the finite weighted analogues of the entropy tests in the
Shao–Shi induction. Applying them to the competitor density suffices for
the projection and terminal KL inequalities used in Live.Rule. This file
does not import or rely on results from their Lean project.
-/
noncomputable section
namespace Live
open Finset EntropyBridge PairProjection Real Function
variable {Ω V A : Type} [Fintype Ω] [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A]

def phi (a : ℝ) := a * log a

def ent (μ f : Ω → ℝ) :=
  (∑ z, μ z * phi (f z)) - phi (∑ z, μ z * f z)

/-- Conditional expectation given the value of g. -/
def cond (μ : Ω → ℝ) (g : Ω → A) (f : Ω → ℝ) (z : Ω) :=
  marginal g (fun y => μ y * f y) (g z) / marginal g μ (g z)

/-- Weighted finite analogue of Optimal.EI. -/
def EI (μ : Ω → ℝ) (v : V → Ω → A) (r : V → ℝ) : Prop :=
  ∀ f, (∀ z, 0 ≤ f z) → (∑ i, r i * ent μ (cond μ (v i) f)) ≤ ent μ f

/-- Weighted finite analogue of Optimal.PinnedAT written with a fixed
placeholder in the exterior observation. -/
def WeightedAT (μ : (V → A) → ℝ) (a : A) (C : V → ℝ) : Prop :=
  ∀ f, (∀ z, 0 ≤ f z) → ent μ f ≤
    ∑ j, C j * ∑ z, μ z * (phi (f z) - phi (cond μ (fun y => update y j a) f z))

variable {μ ρ : Ω → ℝ}

omit [Fintype Ω] in
theorem density_mul (h : Supported ρ μ) (z : Ω) : μ z * (ρ z / μ z) = ρ z := by
  rcases (h.left z).eq_or_lt with hz | hz
  · simp [← hz]
  · exact mul_div_cancel₀ _ (h.support z hz).ne'

theorem ent_ratio (h : Supported ρ μ) (hn : ∑ z, ρ z = 1) :
    ent μ (fun z => ρ z / μ z) = kl ρ μ := by
  simp only [ent,phi,← mul_assoc,density_mul h,hn,log_one,mul_zero,sub_zero,kl]

omit [Fintype A] in
theorem cond_density (h : Supported ρ μ) (g : Ω → A) (z : Ω) :
    cond μ g (fun y => ρ y / μ y) z = marginal g ρ (g z) / marginal g μ (g z) := by
  have he : (fun y => μ y * (ρ y / μ y)) = ρ := funext (density_mul h)
  rw [cond,he]

theorem ent_cond (h : Supported ρ μ) (hn : ∑ z, ρ z = 1) (g : Ω → A) :
    ent μ (cond μ g (fun z => ρ z / μ z)) = kl (marginal g ρ) (marginal g μ) := by
  let d := fun a => marginal g ρ a / marginal g μ a
  rw [← ent_ratio (h.map g) (by rw [marginal_sum,hn])]
  simp only [ent,cond_density h]
  rw [marginal_test g μ d, marginal_test g μ (fun a => phi (d a))]

omit [DecidableEq V] in
theorem EI.projection {v : V → Ω → A} {r : V → ℝ} (test : EI μ v r) :
    Projection μ v r := by
  intro ρ h hn
  have hv := test (fun z => ρ z / μ z) (fun z => div_nonneg (h.left z) (h.right z))
  simp only [ent_ratio h hn,ent_cond h hn] at hv
  exact hv

theorem entropy_drop (h : Supported ρ μ) (hn : ∑ z, ρ z = 1) (g : Ω → A) :
    (∑ z, μ z * (phi (ρ z / μ z) - phi (cond μ g (fun y => ρ y / μ y) z))) =
      kl ρ (refresh g ρ μ) := by
  have hmean : (∑ z, μ z * cond μ g (fun y => ρ y / μ y) z) = 1 := by
    let d := fun a => marginal g ρ a / marginal g μ a
    simp only [cond_density h]
    rw [← marginal_test g μ d]
    simp only [d,density_mul (h.map g),marginal_sum,hn]
  have hc := ent_cond h hn g
  have hd := ent_ratio h hn
  simp only [ent,hmean,density_mul h,hn] at hc hd
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hd,hc,kl_chain h g]

theorem WeightedAT.terminal {μ : (V → A) → ℝ} {a : A} {C : V → ℝ}
    (test : WeightedAT μ a C) : Terminal.Weighted μ a C := by
  intro ρ h hn
  have hv := test (fun z => ρ z / μ z) (fun z => div_nonneg (h.left z) (h.right z))
  simp only [ent_ratio h hn,entropy_drop h hn] at hv
  exact hv

variable {M : ChoiceLaw.Model V A} {x : V → A} {C r : V → ℝ}
    {ν : (V → A) → ℝ} {m : ℝ} {C' : (i : V) → A → ↥(rest i) → ℝ}

/-- Entropy-form base case of the coordinatewise rule. -/
theorem Rule.terminalEntropy (small : (Fintype.card V : ℝ) ≤ m) (hc : ∀ i, 0 ≤ C i)
    {a : A} (base : WeightedAT ν a C) : Rule m M x ν C :=
  Rule.terminal M x ν C small hc a base.terminal

/-- Entropy-form deletion step, allowing a different child vector for
each outcome, subject to a common per-coordinate upper bound. -/
theorem Rule.stepEntropy (hr : ∀ i, 0 ≤ r i) (budget : 1 < ∑ i, r i)
    (proj : EI ν (fun i x => x i) r) (B : V → V → ℝ)
    (dom : ∀ (i : V) (a : A) (j : ↥(rest i)), C' i a j ≤ B i j)
    (drop : ∀ j, ∑ i ∈ rest j, r i * B i j ≤ ((∑ i, r i) - 1) * C j)
    (sub : ∀ i, 0 < r i → ∀ a, Rule m (induce M (rest i)) (restrict (rest i) x)
      (pin ν (rest i) (update x i a)) (C' i a)) : Rule m M x ν C :=
  Rule.step M x ν C r C' hr budget proj.projection B dom drop sub

end Live
