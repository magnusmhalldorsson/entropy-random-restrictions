# Mutual preferences on the complete graph

[Tensorisation and mixing](RewardRange.lean) · [Sharp constant](RewardSharp.lean) · [Threshold](RewardComplete.lean) · [Kernel replay](result.txt)

Each of $n$ people chooses one of the $n$ labels with uniform prior weights. Choosing one's own label represents abstention. Every reciprocal pair contributes a multiplicative factor $R$ to the weight. The [complete-graph model](../../lean/CliqueLaw.lean#L14-L28) uses the [Gibbs weight](../../lean/ChoiceLaw.lean#L42-L47), counting every reciprocal pair twice and dividing by two in the exponent. See also the [tensorisation inequality](../../lean/Global.lean#L43-L47) and the [random-scan update](../../lean/Mixing.lean#L86-L87).

For any real $0<\delta\le 1$, assume $n^\delta\ge 256$ and $1\le R\le n^{1-\delta}$. Set

$$
C_\delta=1+1/\delta+704(1+\delta)(1+2\delta)/\delta.
$$

* [`Clique.Range.tensorisation`](RewardRange.lean#L37) proves approximate entropy tensorisation with coefficient $C_\delta$ under every feasible pinning.
* [`Clique.Range.mixing`](RewardRange.lean#L46) proves total variation error at most $\varepsilon$ for the original random-scan heat bath from every initial distribution once the number of updates is at least $(4+10C_\delta)n\log(n/\varepsilon)$, for $0<\varepsilon\le1/2$.

## Sharp constant and threshold

Write $C_n$ for either the optimal constant of the original distribution or the least common constant over all feasible pinnings. The Boolean argument `pins` selects the original distribution (`false`) or all pinnings (`true`). [Valid and optimal](RewardSharp.lean) specify these quantities. [attained](RewardComplete.lean) proves that the infimum is attained, including for small systems.

* [sharp](RewardSharp.lean#L53-L56) proves, for every sequence $R=R_n\ge 1$ with $n/R\to\infty$,

$$
\frac{C_n}{1+\log R/(2\log(n/R))}\longrightarrow 1.
$$

* [power_limit](RewardSharp.lean#L85-L87) gives $C_n\to 1+\gamma/(2(1-\gamma))$ for $R=n^\gamma$ and fixed $0\le \gamma<1$. In particular, $R=n^{1/3}$ gives the limit $5/4$.
* [bounded_iff](RewardComplete.lean#L44-L46) proves that $C_n$ stays bounded if and only if some fixed $0<\delta<1$ satisfies $R_n\le n^{1-\delta}$ for all sufficiently large $n$. This equivalence allows arbitrary growth of the rewards.

## Proof map

1. [RewardScale](RewardScale.lean) compares probabilities as more people are pinned. A pinned person remains an available choice.
2. [RewardInfluence](RewardInfluence.lean) uses the [exact tilt identity](../../lean/CliqueTilt.lean) and induction on the free set. The change bound retains the initial probability of the target label as a factor.
3. [RewardRows](RewardRows.lean) places the target label last when it is free. [RewardTests](RewardTests.lean) uses a single order for all labels outside the free set, summing their probabilities before taking a uniform bound.
4. [RewardBound](RewardBound.lean) proves the transfer and response column bounds $64R/n$ and $88R/n$. The [full-retention comparison](../../lean/UniformColumns.lean) then gives a bound for any positive scalar $s$. [RewardRange](RewardRange.lean) chooses $s=\delta$ and applies the general mixing theorem.
5. [RewardOrders](RewardOrders.lean) pairs a reveal order with its reverse. Each distinct pair of people contributes the active-label cost in only one direction in each order. The proof uses a separate scalar comparison for the labels that are already pinned.
6. [RewardEvent](RewardEvent.lean) conditions on a reciprocal pair. Only those two people incur local entropy costs. [RewardLower](RewardLower.lean) chooses a least-probable recipient to give a lower bound for all rewards, without requiring a symmetry lemma.
7. [RewardAsymptotics](RewardAsymptotics.lean) bounds the relative error in terms of $\log(n/R)$. [RewardSharp](RewardSharp.lean) takes the limit. [RewardThreshold](RewardThreshold.lean) proves the eventual equivalence, and [RewardFinite](RewardFinite.lean) handles all finite exceptions using paths within the pinned support.

**Scope.** These checks cover the uniform complete graph in the abstract. They do not cover arbitrary graphs or unequal priors and rewards. The earlier [vertex-deletion comparison](../../lean/MutualComparison.lean) concerns the specific reward $n^{1/3}$.

## Reproduce

From the repository root with Python 3, Git and elan available, run

```sh
(cd lean && lake exe cache get)
python3 checks/mutual/verify.py
```

The [driver](verify.py) builds the base modules with the pinned Lean 4.24.0 toolchain. It compiles the extension in a fresh temporary directory, checks the axiom reports and replays the ten targets and their dependencies from an empty kernel environment.
