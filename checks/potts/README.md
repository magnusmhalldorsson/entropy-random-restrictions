# Weighted list Potts models in Lean

[Theorem](PottsTheorem.lean) · [Model](PottsSpace.lean) · [Four-page proof](Block-refresh.pdf) · [Proof in Markdown](BlockRefresh.md) · [Replay record](result.txt)

`WeightedPotts.Model.corollary_nine` gives constants $C,B$ for all weighted list Potts models satisfying the surplus and edge conditions. The theorem chooses them before quantifying over the graph, the palette size and lists, vertex weights, edge factors and absolute slack. It takes no local test, budget, variance, mixing or entropy hypothesis.

* `PinnedConclusion` quantifies over all finite vertex sets, all feasible pinnings and every supported competitor. It gives $D(\rho\Vert\pi)\le C\sum_i e_i$ with the same $C$.
* `MixingConclusion` uses vertices labelled by `Fin n` with $n>0$. Starting from **any** supported law, the random-scan single-site heat bath has total variation error at most $\varepsilon$ at every integer $t\ge Bn\log(n/\varepsilon)$ for $0<\varepsilon\le1/2$.

The proof imports Shao and Shi's projection theorem through the [augmented graph reduction](../projection/README.md). The block refresh argument uses a comparison specific to the Potts law. The supplementary PDF uses the numbering of an earlier draft, where the weighted Potts result was Corollary 9. **The general bounded direct influence corollary remains outside this verification.** The separate targets `corollary_five_inputs` and `tensorisation_of_tests` document the progress along that route.

## What to check against the paper

The manuscript uses the penalty $t$ whereas the formal model stores the agreement factor $\beta=1-t$. The assumptions $0<\delta$, $0<\eta<1$ and $S>0$ occur in the model. The theorem repeats the first two positivity conditions for parameter selection. Vertex weights are bounded by one without requiring equality anywhere. A supported state is an actual assignment in the lists of positive Gibbs weight. Inspect [the observation and normalisation](PottsSpace.lean), [the pinning definition](../../lean/Pinned.lean), [the cost and tensorisation definitions](../../lean/Global.lean) and [the single-site chain](../../lean/Mixing.lean).

## Proof map

1. [PairKL](PairKL.lean) bounds the sum of two marginal divergences using one-sided domination by a multiple of the product law. [Sharp](Sharp.lean) proves this domination across weak cuts using the Potts conditional probabilities, even with hard constraints. [SweepPin](SweepPin.lean) converts it to the cost of a site outside a refreshed block.
2. [TreeBase](TreeBase.lean) defines the weighted growth of a set. [TreeBlocks](TreeBlocks.lean) chooses disjoint blocks with simultaneous bounds on ordinary and weighted boundary sums. [TreeAverage](TreeAverage.lean) charges every new vertex a factor of $p$ under independent retention.
3. [SweepStep](SweepStep.lean) compares the original competitor with its block refresh. [SweepColumn](SweepColumn.lean) sums the resulting inequalities. [SweepTime](SweepTime.lean) chooses the witness size before the retention probability. [SweepGlobal](SweepGlobal.lean) combines retention and absorption to remove the instance-dependent bound.
4. [PottsRules](PottsRules.lean) verifies all the comparison hypotheses and establishes an initial finite bound via [small blocks](../../lean/SmallTests.lean). [PottsTheorem](PottsTheorem.lean) chooses uniform constants and applies the previously checked mixing argument. Only the proof uses block updates.

Opus contributed the Lean proofs of the two-observation and expected tree bounds. The [proof note source](Block-refresh.tex) is self-contained LaTeX.

## The four model estimates

Write $t_{ij}=1-\beta_{ij}$ on edges and zero elsewhere. Lists are finite subsets of a common palette, with weights in $(0,1]$. The state space contains exactly the positive-weight assignments. For some $S,\delta>0$ and $0<\eta<1$, at every vertex the total weight is at least $d_i+S$, where $d_i=\sum_j t_{ij}$, and $S\ge\delta d_i$. Each $t_{ij}$ is at most $(1-\eta)\max(1,S)$.

Put $\kappa=\min(1/2,\delta/(1+\delta))$ and $b=\exp(-1/(\eta\kappa))$. The following estimates hold simultaneously.

* **Direct influence.** [PottsInfluence](PottsInfluence.lean) bounds the total variation distance between actual conditional laws when the exteriors differ only at $j$. The symmetric bound $J_{ij}=t_{ij}/S$ has zero diagonal and row sums at most $1/\delta$. This dominates the matrix of directional maxima in the paper.
* **Probability increase.** [PottsScores](PottsScores.lean) and [PottsConditional](PottsConditional.lean) identify the normalised update law, including hard zeros. [PottsProduct](PottsProduct.lean) bounds an expected product of agreement factors by successive resampling. The amplification constant is $K=1/(\kappa b)$.
* **Pairwise correlation.** [PottsPair](PottsPair.lean) bounds the joint law of the old and redrawn colour below by $\kappa b$ times the product of the marginals. This gives $r=\sqrt{1-\kappa b}<1$ by a covariance argument. The manuscript's range contraction gives the stronger $\sqrt{1-b}$. Either suffices for the qualitative conclusion.
* **Uniform entropic independence.** [PottsSpace](PottsSpace.lean) translates arbitrary feasible pinnings to the [variance theorem](../projection/Pinning.lean), with $T=1/\kappa$. [PottsEntropy](PottsEntropy.lean) instantiates [the marginal entropy bound](../spectral-entropy/README.md) with $A=1+(1+K/2)2e^2K^2T^2$. Independent retention is at least $p^A$ times the original divergence in expectation.

## Reproduction

From the repository root with Python 3, Git, Elan and Lake available, run

```sh
python3 checks/potts/verify.py
```

The [driver](verify.py) uses the [projection project's checkout and build](../projection/verify.py) and its pinned Lean 4.33.1 toolchain. A fresh run downloads the upstream source, pinned dependencies and Mathlib cache. Use `--checkout /path/to/dedicated-checkout` to keep or reuse that upstream build. Use `--jobs 1` to reduce peak memory.

All 64 local modules are compiled in an empty temporary directory. Source adaptations are confined to temporary build files. [compat.json](compat.json) lists edits applied to temporary copies only, as triples of line number, required old line and replacement (null deletes a line). They adapt one import, tactic syntax and lemma names. The driver rejects unexpected lines or unused files. The [replay checker](../projection/Replay.lean) visits each target's actual proof dependencies separately, starting from an empty Lean kernel environment and allowing only the standard three axioms. The closure sizes overlap. This checks proof terms using Lean's own kernel. Matching the formal statements to the manuscript requires human review.
