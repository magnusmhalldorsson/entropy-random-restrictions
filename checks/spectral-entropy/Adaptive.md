# Choosing the reveal order for the marginal entropy bound

The only change needed in the argument for bounded tests is to choose the next coordinate after looking at the current conditional laws. This removes the average over reveal orders. It also lets us apply spectral independence to the marginal density ratios directly.

Use the notation in the [proof guide](README.md). Fix $h_i$ with $|h_i|\leq1$, $H=\sum_i h_i(X_i)$ and $0\leq t\leq1$. Tilt the reference law $\pi$ by $e^{tH}$ to get $\nu$. Assign each free site a fixed budget
$$
b_i=\frac{ct^2}{4}\mathbb E_{\pi_i} h_i^2,\qquad c=2e^2K^2T^2.
$$
The expectations in these budgets always use the initial pinned law $\pi$.

At a history with remaining sites $U$, let $\sigma$ and $\tau$ be the conditional laws of $\pi$ and $\nu$. Define
$$
L=t(\mathbb E_\tau H-\mathbb E_\sigma H)-D(\tau\Vert\sigma).
$$
Write $L_{i,a}$ for this quantity after additionally revealing $X_i=a$. The chain rule gives
$$
q_i:=L-\mathbb E_{a\sim\tau_i}L_{i,a}
=t\,\operatorname{Cov}_\sigma(H,r_i(X_i))-D(\tau_i\Vert\sigma_i),
\qquad r_i=\tau_i/\sigma_i-1 .
$$
Only values on the positive support matter. This identity uses the reference conditional expectation of $H$ after seeing the new symbol. The corresponding tilted conditional expectations telescope.

Set $G=\sum_{i\in U}r_i(X_i)$, $D_*=\sum_{i\in U}D(\tau_i\Vert\sigma_i)$ and $B_U=\sum_{i\in U}\mathbb E_{\pi_i}h_i^2$. The probability comparisons give $\sigma_i\leq K\pi_i$ and $\tau_i\leq e^2K\sigma_i$. Spectral independence applied under $\sigma$ gives
$$
\operatorname{Var}_\sigma H\leq TK B_U,
\qquad
\operatorname{Var}_\sigma G
\leq T\sum_{i\in U}\mathbb E_{\sigma_i}r_i^2\leq 2Te^2K D_* .
$$
Consequently
$$
\sum_{i\in U}q_i=t\operatorname{Cov}_\sigma(H,G)-D_*
\leq t\sqrt{c B_U D_*}-D_*
\leq \frac{ct^2}{4}B_U=\sum_{i\in U} b_i .
$$

For every nonempty $U$ some $i\in U$ satisfies $q_i\leq b_i$. Reveal that site. By induction each positive branch has $L_{i,a}\leq\sum_{j\in U\setminus\{i\}}b_j$. Thus $L\leq\sum_{j\in U}b_j$. At the base case $H$ is fixed and $L\leq0$. At the root $L=\log\mathbb E_\pi e^{t(H-\mathbb E_\pi H)}$, as required.

The choice of $i$ depends on the test and on the current laws. It serves only to bound the moment. The random subset used later for entropy tensorisation can still be chosen independently of the competitor.
