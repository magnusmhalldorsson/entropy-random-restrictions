# From spectral independence to marginal entropy

[Main theorem](SIEnd.lean) · [UniformEI definition](../../lean/EntropyBridge.lean#L659-L664) · [Verification record](result.txt)

Let $v_i$ be observations on a finite state space and let $\mu$ be a nonnegative mass function. Suppose that after every feasible pinning the reference distribution $\pi$ on the remaining sites $S$ satisfies

* [spectral independence](SICharge.lean) with variance multiplier $T\geq1$ for arbitrary real functions of individual observations,
* [exterior domination](SIUpper.lean) by $K\geq1$, meaning that conditioning on the rest can increase the probability of any symbol at a free site by a factor of at most $K$.

Then for every such $\pi$ and every supported probability distribution $\rho$,

$$
\sum_{i\in S}D(\rho_i\Vert\pi_i)
\leq [1+(1+K/2)\,2e^2K^2T^2]D(\rho\Vert\pi).
$$

The conclusion of `SpectralEntropy.proposition_eight` is precisely the hypothesis of [Independent.retention](../../lean/Independent.lean#L91-L95). [SIApply.lean](SIApply.lean) applies it to obtain Bernoulli retention and then tensorisation under the remaining local tests and budgets. It requires no lower bound on positive symbol probabilities. A pinning is always normalised, so the underlying mass function need not be normalised separately.

## How the Lean proof chooses a reveal order

The [short mathematical proof](Adaptive.md) explains the choice. The paper averages over random orders. The formal proof instead chooses a coordinate from the current conditional law at each step. This gives the same bound and allows the next choice to depend on the outcome.

For a bounded additive test $H=\sum_i h_i(X_i)$, fix $0\leq t\leq1$ and let $\nu$ be the exponential tilt of $\pi$ by $tH$. At a history with free sites $U$ write $\sigma$ and $\tau$ for the current reference and tilted laws. Assign each original free coordinate the fixed budget

$$
b_i=\tfrac14 c t^2\mathbb E_{\pi_i} h_i^2,\qquad c=2e^2K^2T^2.
$$

1. [SIChain.lean](SIChain.lean) studies $t(\mathbb E_\tau H-\mathbb E_\sigma H)-D(\tau\Vert\sigma)$. Its drop in expectation on revealing $i$ is the expected change in the reference prediction times $t$, less $D(\tau_i\Vert\sigma_i)$. This identity follows from the KL chain rule. Conditioning preserves the tilt.
2. [SIRatio.lean](SIRatio.lean) proves $\sigma_i\leq K\pi_i$ and $\tau_i\leq e^2K\sigma_i$. [SIChi.lean](SIChi.lean) bounds chi-square divergence by $2e^2K$ times KL using a Hellinger inequality. This handles zero masses explicitly.
3. [SICharge.lean](SICharge.lean) writes the sum of the expected changes in prediction as one covariance of $H$ with $\sum_{i\in U}(\tau_i/\sigma_i-1)(X_i)$. Applying the variance bound to these two additive functions and completing the square bounds the sum of the drops by $\sum_{i\in U}b_i$.
4. Some site therefore has a drop at most $b_i$. [SIReveal.lean](SIReveal.lean) chooses such a site, then inducts on the other sites separately on each positive branch. Each budget is spent once. [SIMoment.lean](SIMoment.lean) converts the resulting bound to the centred exponential moment estimate.
5. [SIClipping.lean](SIClipping.lean) applies the entropy variational inequality to clipped marginal ratios and to the remaining large ratios. [SIUpper.lean](SIUpper.lean) bounds the exponential moment of the latter by successively using exterior domination. [SIEnd.lean](SIEnd.lean) combines the two estimates, with the constants displayed above.

## Reproduce

With Git, elan and Python 3, run from the root of this repository

```sh
(cd lean && lake exe cache get)
python3 checks/spectral-entropy/verify.py
```

The [driver](verify.py) builds the necessary main library modules with Lean 4.24.0. It compiles the additional modules in a temporary directory and replays the named targets and their dependencies from an empty kernel environment. The original [557-declaration audit](../../lean/VERIFICATION.md) is separate.

The [combined Potts check](../potts/README.md) adapts this proof to upstream Lean 4.33.1, translates the [weighted variance estimate](../projection/README.md) and proves tensorisation and mixing by a [block refresh argument](../potts/BlockRefresh.md). The general bounded direct influence corollary remains to be formalised.
