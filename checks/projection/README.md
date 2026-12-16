# Weighted Potts variance under arbitrary pinnings

[Final statement](Pinning.lean#L236-L255) · [Reduction to forced leaves](Reduction.lean) · [Kernel results](result.txt)

For the weighted list Potts law, [`WeightedPotts.pinned_variance`](Pinning.lean#L236-L255) gives the spectral independence hypothesis of the marginal entropy bound. Let $P$ be any subset of the sites and $z$ a feasible choice of their colours. Write $\pi$ for the distribution conditional on $X_P=z_P$. For arbitrary real one-site functions $u_i$,

$$
\operatorname{Var}_\pi\left(\sum_i u_i(X_i)\right)
\leq \frac{1}{\kappa}\sum_i\operatorname{Var}_\pi(u_i(X_i)),
\qquad \kappa=\min\{1/2,\delta/(1+\delta)\}.
$$

## Match to the paper

* The finite graph is simple. Lists use natural numbers in a common finite palette. Activities on the lists are in $(0,1]$. An edge has agreement factor $\beta_{ij}=1-t_{ij}\in[0,1]$. The [original mass](Reduction.lean#L51-L55) multiplies vertex activities by the factors of monochromatic edges. Hard constraints may give mass zero.
* Put $W_i=\sum_{a\in A_i}w_i(a)$ and $d_i=\sum_{e\ni i}(1-\beta_e)$. The theorem assumes $\delta,S>0$, $W_i\geq d_i+S$ and $S\geq\delta d_i$ for every site of the original graph. The separate edge bound involving $\eta$ in the Potts theorem is unnecessary for this variance step.
* [Conditional variance](Pinning.lean#L195-L203) uses the original mass restricted to the positive support satisfying the pinning, divided by its total mass there. The sum includes pinned sites, whose conditional variances vanish. One may set their observables to zero.

## Proof map

1. [Check.lean](Check.lean) expands the spare and leaf hypotheses of Shao and Shi’s [`Optimal.Field.projected`](https://github.com/KeShih/proper-coloring-rapid-mixing/blob/1d16bbff8e1a0b9b97e504be4b5ae4b12831b494/optimal-coloring/Optimal/Field/Projected.lean#L43-L61). It proves a normalised inequality for a centred sum with common rate on sites carrying nonzero observables.
2. [Reduction.lean](Reduction.lean#L15-L138) constructs one singleton leaf per listed colour, with agreement factor $w_i(a)$. The spare at an original site is $W_i-d_i$ and the spare at the leaf is $w_i(a)$. The proof takes auxiliary weights $\kappa W_i$ and $w_i(a)$ respectively. The leaf observable is zero.
3. [Weight and support](Reduction.lean#L140-L300) are checked explicitly. Exactly one leaf edge per original vertex is monochromatic. Every positive assignment extends uniquely, and every positive augmented assignment arises this way. The bijection preserves unnormalised mass, the partition function and weighted sums.
4. [Normalisation and centring](Reduction.lean#L309-L477) use a greedy colouring of the hard edges to prove positivity of the partition function. Subtracting the individual means then gives the variance inequality on the original graph.
5. [Pinning.lean](Pinning.lean) fixes one site at a time. To avoid changing the vertex type, it gives the pinned site a singleton list and resets each incident edge factor to one. The original factors are absorbed into the neighbours’ activities. Zero activities are removed. The proof preserves $\kappa W_i\leq W_i-d_i$ and positivity, including at pinned vertices. [Induction](Pinning.lean#L207-L230) identifies the resulting mass and support with the original ones restricted to the pinning event. In particular an edge between two pinned vertices contributes just once.

**Scope.** This check supplies the variance estimate. The [combined Potts check](../potts/README.md) applies [the marginal entropy bound](../spectral-entropy/README.md) and proves tensorisation and mixing by an alternative argument. The general bounded direct influence corollary remains to be formalised.

## Reproduce

From the repository root with Git, Python 3, elan and network access, run

```sh
python3 checks/projection/verify.py
```

The [driver](verify.py) fetches the pinned commit and dependencies in a temporary directory, gets the Mathlib cache, and builds the projection target from source with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. It compiles the three local modules in a fresh temporary directory. Allow several GB for the build plus the toolchain. For repeated runs, pass `--checkout /path/to/dedicated-checkout` with a fresh directory on the first run. Use the default fresh checkout for an independent audit.

[Replay.lean](Replay.lean) finds the theorem by name and defining module, traverses types and bodies including opaque values, and collects the required inductive families. It rejects unsafe or partial dependencies and axioms outside `propext`, `Classical.choice` and `Quot.sound`. It starts with an empty kernel environment at trust level zero, installs the quotient primitives once, replays the remaining declarations with Lean's own kernel and compares the resulting types, universe parameters and available bodies with the originals.

This is an independent run using the standard Lean kernel. It relies on the Lean toolchain, including its reader for compiled modules. Each of the three targets (upstream projection, weighted variance and pinned variance) is replayed in a separate empty environment, including its Mathlib dependencies. The dependency counts overlap. Other upstream results and the rest of the manuscript are outside this check.
