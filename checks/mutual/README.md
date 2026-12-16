# Mutual preferences on the complete graph

[Tensorisation and mixing](RewardRange.lean) · [Pinned estimate](RewardBound.lean) · [Kernel replay](result.txt)

Each of $n$ people chooses one of the $n$ labels with uniform prior weights. Choosing one's own label represents abstention. Every reciprocal pair contributes a multiplicative factor $R$ to the weight. The formal model is [Clique.law](../../lean/CliqueLaw.lean).

For any real $0<\delta\le 1$, assume $n^\delta\ge 256$ and $1\le R\le n^{1-\delta}$. Set

$$
C_\delta=1+1/\delta+704(1+\delta)(1+2\delta)/\delta.
$$

* `Clique.Range.tensorisation` proves approximate entropy tensorisation with coefficient $C_\delta$ under every feasible pinning.
* `Clique.Range.mixing` proves total variation error at most $\varepsilon$ for the original random-scan heat bath from every initial distribution once the number of updates is at least $(4+10C_\delta)n\log(n/\varepsilon)$, for $0<\varepsilon\le1/2$.

## Proof map

1. [RewardScale](RewardScale.lean) compares probabilities as more people are pinned. A pinned person remains an available choice.
2. [RewardInfluence](RewardInfluence.lean) uses the [exact tilt identity](../../lean/CliqueTilt.lean) and induction on the free set. The change bound retains the initial probability of the target label as a factor.
3. [RewardRows](RewardRows.lean) places the target label last when it is free. [RewardTests](RewardTests.lean) uses a single order for all labels outside the free set, summing their probabilities before taking a uniform bound.
4. [RewardBound](RewardBound.lean) proves the transfer and response column bounds $64R/n$ and $88R/n$. The [full-retention comparison](../../lean/UniformColumns.lean) then gives a bound for any positive scalar $s$. [RewardRange](RewardRange.lean) chooses $s=\delta$ and applies the general mixing theorem.

The result here concerns the uniform complete graph. The wider model with unequal probabilities and rewards and the sharp limiting constant are separate questions. The earlier [vertex-deletion comparison](../../lean/MutualComparison.lean) concerns the specific reward $n^{1/3}$.

## Reproduce

From the repository root with Python 3, Git and elan available, run

```sh
(cd lean && lake exe cache get)
python3 checks/mutual/verify.py
```

The [driver](verify.py) builds the base modules with the pinned Lean 4.24.0 toolchain. It compiles the extension in a fresh temporary directory, checks the axiom reports and replays the three targets and their dependencies from an empty kernel environment.
