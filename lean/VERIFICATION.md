# Guide to the formal statements

The project contains 73 Lean source files. [GeneralFramework.lean](GeneralFramework.lean) imports the project and requests axiom reports for 557 declarations. Start with [Master.lean](Master.lean) for the general theorem, or [MutualComparison.lean](MutualComparison.lean) for the concrete example.

## Random restrictions and conditional influences

1. [Pinned.lean](Pinned.lean) models a feasible pinning by fixing the complement of a free set on an event of positive mass. The finite state space has site observations that jointly identify each state. A competitor must be supported on the reference law.
2. [Criterion.Test](Criterion.lean) specifies the distribution of the retained set, its regular subset, the entropy retention inequality and the per-site budgets. The regular subset is fixed for each retained set. Numerical bounds dominate the local tests on every feasible exterior. [Master.localCheck](Master.lean) supplies the particular tests used in the theorem.
3. [History.lean](History.lean) and [Groups.lean](Groups.lean) implement the reveal orders. The code records free blocks just before a reveal. [SpectralInverse.lean](SpectralInverse.lean), [Proposition.lean](Proposition.lean) and [ColumnCost.lean](ColumnCost.lean) convert the local estimates to column bounds. [SmallBlock.lean](SmallBlock.lean) treats within-block costs.
4. [Global.lean](Global.lean) absorbs the exceptional charges by induction on the free set. [Master.theorem_one](Master.lean) gives the pinned coefficient $C$ in the [overview](../README.md). [Independent.retention](Independent.lean) supplies the retention hypothesis from uniform entropic independence. The local tests and budgets are still required.
5. [Master.mixing_time](Master.lean) assumes one-site probability amplification by at most $K$ after pinning and $\log K\leq c n^d$ for $c,d\geq0$. For $0<\varepsilon\leq1/2$, total variation distance from any supported start is at most $\varepsilon$ once the integer number of updates is at least $(4+C(2c+d+5))n\log(n/\varepsilon)$.

## Mutual choices and vertex deletion

On the complete graph each person chooses one of the $n$ labels with uniform prior weights. A self-label denotes abstention. Every reciprocal pair multiplies the weight by $R=n^{1/3}$. The following bounds assume $n\geq 10^{12}$.

* [Clique.comparison](MutualComparison.lean) gives tensorisation with coefficient $5+180000/\sqrt{R}\leq1805$ under every feasible pinning. [Clique.worst_start](MutualComparison.lean) gives the sufficient update count $14444n\log(n/\varepsilon)$ for $0<\varepsilon\leq1/2$.
* [Clique.random_restrictions](MutualPreferences.lean) gives a separate bound using independent retention. The sharper pinned bound uses [SharperClique.lean](SharperClique.lean).
* [Clique.functional_separation](MutualPreferences.lean) proves that certificates exist and that every certificate in this class has average initial coefficient at least $(n/m)^{1/5}/(3\exp(11/10))$ for terminal cutoff $m\geq1$. The weights at each node must work for all competitors. [LiveFunctional.lean](LiveFunctional.lean) relates the functional and relative entropy formulations. This lower bound concerns the proof rule alone.

## Reproduce

Install elan, Git and Python 3. Run the following from this directory with network access for dependencies. The project pins Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```sh
lake exe cache get
python3 verify.py
```

The [driver](verify.py) builds the project and compares Lean's output with [AXIOMS.txt](AXIOMS.txt). It checks the target count, uniqueness and axiom allowlist. It then adapts the pinned toolchain's Lean.Replay source to visit those roots in the kernel environment, preserving private names and installing quotient primitives once. The replay starts from an empty environment and includes the dependencies used by the targets. See the [run summary](result.txt). To inspect the statements and axiom reports alone, run `lake build` followed by `lake env lean GeneralFramework.lean`.

The [Shao–Shi check](../checks/projection/README.md) is an independent project. This Lean library does not import Shao and Shi's theorem.
