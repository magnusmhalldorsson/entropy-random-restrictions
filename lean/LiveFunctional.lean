import LiveEquiv

/-!
# A weighted entropy-form certificate

This transcription uses the two functional tests in Shao and Shi's
vertex-deletion argument with all expectations taken in the actual
reference distribution. Allow a different coefficient vector after each
outcome. A common coordinatewise bound is required at each step.
-/
noncomputable section
namespace Live
open Finset ChoiceLaw EntropyBridge Real
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

inductive Functional {A : Type} [Fintype A] [DecidableEq A] (m : ℝ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V], Model V A →
      (V → A) → ((V → A) → ℝ) → (V → ℝ) → Prop where
  | terminal {V : Type} [Fintype V] [DecidableEq V]
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C : V → ℝ)
      (small : (Fintype.card V : ℝ) ≤ m) (nonneg : ∀ i, 0 ≤ C i)
      (a : A) (valid : WeightedAT μ a C) : Functional m M x μ C
  | step {V : Type} [Fintype V] [DecidableEq V]
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C r : V → ℝ)
      (C' : (i : V) → A → ↥(rest i) → ℝ)
      (hr : ∀ i, 0 ≤ r i) (budget : 1 < ∑ i, r i)
      (proj : EI μ (fun i x => x i) r)
      (B : V → V → ℝ)
      (dom : ∀ (i : V) (a : A) (j : ↥(rest i)), C' i a j ≤ B i j)
      (drop : ∀ j, ∑ i ∈ rest j, r i * B i j ≤ ((∑ i, r i) - 1) * C j)
      (sub : ∀ i, 0 < r i → ∀ a, Functional m (induce M (rest i)) (restrict (rest i) x)
        (pin μ (rest i) (Function.update x i a)) (C' i a)) : Functional m M x μ C
  | split {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C : V → ℝ)
      (S : Fin q → Finset V) (p : Parts M S) (C' : (j : Fin q) → ↥(S j) → ℝ)
      (dom : ∀ j (i : S j), C' j i ≤ C i)
      (sub : ∀ j, Functional m (induce M (S j)) (restrict (S j) x)
        (pin μ (S j) x) (C' j)) : Functional m M x μ C

variable {M : Model V A} {x : V → A} {C : V → ℝ} {μ : (V → A) → ℝ} {m : ℝ}

theorem Functional.toRule (h : Functional m M x μ C) : Rule m M x μ C := by
  induction h with
  | terminal M x μ C small nonneg a valid =>
    exact Rule.terminalEntropy small nonneg valid
  | step M x μ C r C' hr budget proj B dom drop _ ih =>
    exact Rule.stepEntropy hr budget proj B dom drop ih
  | split M x μ C S p C' dom _ ih =>
    exact Rule.split M x μ C S p C' dom ih

theorem functional_iff (hp : ∀ z, 0 < μ z) (hn : ∑ z, μ z = 1) :
    Functional m M x μ C ↔ Rule m M x μ C := by
  refine ⟨fun h => h.toRule,?_⟩
  intro h
  induction h with
  | terminal M x μ C small nonneg a valid =>
    exact Functional.terminal M x μ C small nonneg a ((weighted_iff hp hn a C).mpr valid)
  | step M x μ C r C' hr budget proj B dom drop _ ih =>
    refine Functional.step M x μ C r C' hr budget ((ei_iff hp hn _ _).mpr proj)
      B dom drop ?_
    exact fun i hi a => ih i hi a (pin_valid hp _ _).1 (pin_valid hp _ _).2
  | split M x μ C S p C' dom _ ih =>
    refine Functional.split M x μ C S p C' dom ?_
    exact fun j => ih j (pin_valid hp _ _).1 (pin_valid hp _ _).2

theorem functional_exists [Nonempty A] (hm : 1 ≤ m) (M : Model V A) (x : V → A)
    (hp : ∀ y, 0 < μ y) (hμ : ∑ y, μ y = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ Functional m M x μ (fun _ => C) := by
  obtain ⟨C,hC,h⟩ := rule_exists hm M x hp hμ
  exact ⟨C,hC,(functional_iff hp hμ).mpr h⟩

theorem Functional.lower [Nonempty A] [Nonempty V]
    (hB : 1001 ≤ (Fintype.card A : ℝ)) (hm : 1 ≤ m) (hx : abstains M x)
    (h : Functional m M x (M.prob (Mutual.reward (Fintype.card A))) C) :
    ((Fintype.card V : ℝ) / rank M) ^ (1/5 : ℝ) / (3 * Real.exp (11/10) * m) ≤
      (∑ i, C i) / Fintype.card V :=
  Live.lower hB hm hx h.toRule.toProof

end Live
