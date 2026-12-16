# Entropy tensorisation from random restrictions

**Magnús M. Halldórsson and Chhaya Trehan** · Reykjavík University

This repository accompanies the paper *Entropy tensorisation from random restrictions*. It contains Lean proofs, kernel replay scripts and two supplementary arguments.

[General theorem](lean/VERIFICATION.md) · [Colourings and Potts models](checks/potts/README.md) · [Mutual preferences](checks/mutual/README.md) · [Reproduction instructions](#reproducing-the-results)

How much relative entropy survives when a random set of coordinates is left free and the others are revealed? We use the answer to bound the entropy of a distribution by a sum of single-site conditional entropies. The same criterion treats forbidden colours and choices whose probabilities can increase by a large factor.

## Main result

After every feasible pinning, suppose that an expected fraction $\theta>0$ of the relative entropy survives for every supported competitor. Suppose also that the local influence tests in the general criterion hold, with expected regular and exceptional charges at each site bounded by $B_*$ and $\gamma\theta$, respectively, where $0\leq\gamma<1$. Then the entropy tensorisation constant after every feasible pinning is at most

$$
C=\max\left\{1,\frac{B_*}{(1-\gamma)\theta}\right\}.
$$

With the additional probability amplification and growth hypotheses of that criterion, this yields $O(n\log(n/\varepsilon))$ random-scan heat-bath updates from any feasible start for fixed parameters.

## What can be checked in Lean?

| Result | Scope of the formal statement | Entry point |
| --- | --- | --- |
| General criterion | Tensorisation under pinning and a worst-start mixing bound | [Master.lean](lean/Master.lean) |
| Independent restrictions | Uniform entropic independence with parameter $A$ gives retention $p^A$ when each site is kept independently with probability $p$ | [Independent.lean](lean/Independent.lean) |
| Marginal entropy | Spectral independence and exterior domination under all feasible pinnings imply uniform entropic independence, with the paper’s constants | [SIEnd.lean](checks/spectral-entropy/SIEnd.lean) · [Proof guide](checks/spectral-entropy/README.md) |
| Weighted variance under pinning | Reduction to Shao and Shi’s projection theorem using a leaf for each listed colour, with kernel replay of the upstream theorem | [Pinning.lean](checks/projection/Pinning.lean) · [Projection check](checks/projection/README.md) |
| Weighted list Potts models | Uniform pinned entropy tensorisation and worst-start random-scan mixing via a block refresh proof | [Theorem](checks/potts/PottsTheorem.lean) · [Four-page proof](checks/potts/Block-refresh.pdf) · [Verification](checks/potts/README.md) |
| Mutual preferences on a clique | Pinned tensorisation and worst-start mixing for $1\le R\le n^{1-\delta}$ and $n^\delta\ge 256$ | [Theorem](checks/mutual/RewardRange.lean) · [Proof guide](checks/mutual/README.md) |
| Vertex deletion | Lower bound for the specified recursive certificates for $R=n^{1/3}$ and $n\geq 10^{12}$ | [MutualPreferences.lean](lean/MutualPreferences.lean) |

## How the formal results relate to the paper

**Colourings.** Set the penalty on each edge to one to obtain weighted proper list colourings. Give every vertex the same palette and every colour weight one to obtain ordinary uniform colourings. In both cases take $S=\max\{2,\delta\Delta\}$ and $\eta=1/2$ under the surplus conditions in the paper. These are specialisations of the weighted Potts theorem. The [block refresh proof](checks/potts/BlockRefresh.md) establishes tensorisation and mixing directly for that model. The more general corollary on bounded direct influence remains outside the formalisation.

**Mutual preferences.** The [complete-graph proof](checks/mutual/README.md) covers the full polynomial reward range for uniform priors. The separate [deletion example](lean/MutualComparison.lean) takes $R=n^{1/3}$. For this example the average coefficient required by the specified vertex-deletion rule diverges for terminal size $m=o(n)$. The [sharp asymptotic constant](checks/mutual/RewardSharp.lean) and the [boundedness threshold](checks/mutual/RewardComplete.lean) are verified for both the original law and the worst pinning on the complete graph. The extensions to arbitrary graphs and unequal priors and rewards remain outside these checks.

**Numbering.** Some Lean names and supplementary notes retain earlier draft numbers. Corollary 5 concerns bounded direct influence, Proposition 8 concerns marginal entropy and Corollary 9 concerns weighted list Potts models. The links above identify results by subject.

## Reproducing the results

Install Git, Python 3 and [elan](https://github.com/leanprover/elan). Run these commands from the repository root with network access and several GB of free disk space. Each check has its own guide and a saved replay record.

| Check | Lean version | Guide | Replay record |
| --- | --- | --- | --- |
| General theorem and deletion example | 4.24.0 | [Main project](lean/VERIFICATION.md) | [557 declarations](lean/result.txt) |
| Mutual preferences on the complete graph | 4.24.0 | [Reward range](checks/mutual/README.md) | [Ten targets](checks/mutual/result.txt) |
| From spectral independence to marginal entropy | 4.24.0 | [Marginal entropy](checks/spectral-entropy/README.md) | [Eight targets](checks/spectral-entropy/result.txt) |
| Shao–Shi projection and the reduction under pinning | 4.33.1 | [Projection](checks/projection/README.md) | [Three targets](checks/projection/result.txt) |
| Weighted list Potts theorem | 4.33.1 | [Combined check](checks/potts/README.md) | [Three targets](checks/potts/result.txt) |

```sh
(cd lean && lake exe cache get && python3 verify.py)
python3 checks/mutual/verify.py
python3 checks/spectral-entropy/verify.py
python3 checks/projection/verify.py
python3 checks/potts/verify.py
```

The last two scripts fetch the same [pinned upstream revision](https://github.com/KeShih/proper-coloring-rapid-mixing/tree/1d16bbff8e1a0b9b97e504be4b5ae4b12831b494). To reuse the build, pass the same `--checkout /path/to/dedicated-checkout` to both scripts, starting with an empty directory. The combined check adapts temporary copies of selected modules for Lean 4.33.1.

Kernel replay checks the formal statements and their proof dependencies. Comparing those statements with the paper requires mathematical review. AI tools contributed to the research, writing, formalisation and verification.
