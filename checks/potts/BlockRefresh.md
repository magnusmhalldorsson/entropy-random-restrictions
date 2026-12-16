# A block refresh proof of the weighted Potts bound

This is a separate proof of the weighted list Potts theorem. It uses the marginal entropy and small-block estimates from the paper, with a different argument for controlling the costs of the exceptional vertices. The central extra fact for Potts is a **one-sided multiplicative comparison** across a weak cut. An additive total variation bound alone does not give that comparison.

## The result

For a finite graph give each list entry weight $0<w_i(a)\le1$ and multiply by $1-t_{ij}$ for every monochromatic edge, with $0\le t_{ij}\le1$. Normalise on the positive support. Write $W_i=\sum_a w_i(a)$ and $d_i=\sum_j t_{ij}$. For fixed $\delta>0$, $0<\eta<1$, suppose some $S>0$ satisfies

$$
W_i\ge d_i+S,\qquad \delta d_i\le S,\qquad t_{ij}\le(1-\eta)\max(1,S).
$$

Then after every feasible pinning, $D(\rho\Vert\pi)\le C\sum_i e_i$ for every supported competitor. On $n\ge1$ vertices the random-scan heat bath from any supported start has total variation error at most $\varepsilon$ after $Bn\log(n/\varepsilon)$ updates, rounded up, for $0<\varepsilon\le1/2$. Both constants depend only on $\delta,\eta$.

## 1. What changes after a refresh?

Write $D_U$ for the expected conditional divergence on $U$ and $e_i=D_{\{i\}}$. The expectation over the exterior is always under the competitor $\rho$. Write $\rho^F$ for the law obtained by keeping the exterior of $F$ and redrawing $F$ jointly from the reference conditional distribution. The chain rule gives, for $F\subseteq U$,

$$
D_U(\rho)=D_F(\rho)+D_U(\rho^F),\qquad e_i(\rho^F)=0\quad(i\in F).
$$

For $j\notin F$, data processing also gives $e_j(\rho^F)\le D_{F+j}(\rho)-D_F(\rho)$. Indeed, conditional on the exterior of $F+j$, the refreshed law has precisely the original marginal divergence at $j$, and conditioning the cost at $j$ on $F$ can only use up part of this total divergence.

Here $F+j$ denotes $F\cup\{j\}$. Let $J_{ij}=t_{ij}/S$, $L=\max(1,1/\delta)$ and $d_j(F)=\sum_{i\in F}J_{ij}$. We will use the following estimate when $d=d_j(F)\le 1/32$.

$$
e_j(\rho^F)\le e_j(\rho)+32d\big(D_F(\rho)+e_j(\rho)\big). \tag{1}
$$

Its strength is the coefficient proportional to $d$ on **both** costs. It is enough to prove this for single exterior sites, even when the redrawn block has many vertices.

## 2. The two-variable inequality

Consider two observations with joint reference law at most $1+t$ times the product of their reference marginals, $t\ge0$. Write $u,v$ for the two marginal density ratios of a competitor, $M_1,M_2$ for its marginal divergences and $D$ for its full divergence. Then

$$
M_1+M_2\le (1+4t)D. \tag{2}
$$

The entropy variational inequality, or the scalar log bound applied on the positive support, gives $M_1+M_2\le D+\mathbb E_\pi uv-1$. To estimate the excess, test the one-sided comparison on

$$
\begin{aligned}
R(u,v)&=uv-u-v+1+2(\sqrt u-1)^2+2(\sqrt v-1)^2\\
&=(\sqrt{uv}-1)^2+(\sqrt u+\sqrt v-2)^2\ge0.
\end{aligned}
$$

Under the product law the first four terms cancel in expectation. The other two expectations agree under both laws. Hence $\mathbb E_\pi uv-1\le2t(M_1+M_2)\le4tD$, using $(\sqrt u-1)^2\le u\log u-u+1$ and data processing. No division by a joint atom of zero mass is needed.

## 3. Why Potts gives the needed one-sided comparison

Pin the exterior of $F+j$. Fix a colour $a$ at $j$ and compare its heat-bath probabilities at two feasible exteriors $x,z$. The normalisers differ by at most $\sum_{i\in F}t_{ij}=Sd$ in either direction, since a change at $i$ can remove at most $t_{ij}$ of total weight. Both are at least $S$. The new numerator is at least the old numerator times the product of the new agreement factors on $F$. Thus

$$
P_j(x,a)\ge (1-d)P_j(z,a)
\prod_{i\in F}(1-t_{ij}{\bf1}_{x_i=a}).
$$

Each site has probability at most $1/\max(1,S)$ of any particular colour. Averaging the product gives at least $1-d$ by the union bound for products. Consequently $\pi_j(a)\ge(1-d)^2 P_j(z,a)$, so $P_j(z,a)\le(1+4d)\pi_j(a)$ when $d\le1/8$.

Apply (2) to the observations $j$ and its exterior in this pinned system, with $t=4d$. After averaging over the original pin, the two marginal divergences are $D_{F+j}-D_F$ and $D_{F+j}-e_j$. We obtain

$$
(1-16d)D_{F+j}\le D_F+e_j.
$$

For $d\le1/32$, use $(1-16d)^{-1}\le1+32d$ and the inequality at the start to get (1).

## 4. How to find blocks that control weighted costs

Fix a size $m$ to be chosen shortly. By the small-block estimate the cost of redrawing any nonempty $F$ of size at most $m$ satisfies $D_F\le C_0\sum_{i\in F}e_i$, uniformly over pinnings. Take $C_0\ge1$. Write $a=128 C_0(1+m^2)$ and $\epsilon_0=(1+m^2)/a$.

For a retained set $U$ and $0<p\le1$, assign a score to each nonempty $F\subseteq U$. Set $s(F)=1$ for $|F|>m$, and otherwise set

$$
s(F)=p^m+a\sum_{j\in U\setminus F} d_j(F)\,s(F+j).
$$

For $i\in U$ let $z_i$ be the minimum score over sets containing $i$ and choose a minimiser $D_i$. For $z_i<1$, the set $D_i$ has size at most $m$. Every extension $D_i+j$ has score at least both $z_i$ and $z_j$. Therefore

$$
\sum_{j\notin D_i} d_j(D_i)\le 1/a,\qquad
\sum_{j\notin D_i} d_j(D_i)z_j\le z_i/a ,
$$

where all sums here and below stay inside $U$. Positivity of the additive term permits cancellation of $z_i$.

Partition the sites with $z_i<1$ by identical membership in **all** the selected low-score sets. Each such block $F$ lies inside $D_i$ for every member $i$. A site in $D_i$ has score at most $z_i$, so all members of a block have the same score. A separating set witnesses that any edge between different membership classes has weight at most $1/a$, by symmetry. In passing from $D_i$ to $F$ there are at most $m^2$ new boundary pairs, and each new endpoint has score at most $z_i$. Hence

$$
\sum_{j\notin F}d_j(F)\le\epsilon_0,\qquad
\sum_{j\notin F}d_j(F)z_j\le\epsilon_0 z_i\quad(i\in F). \tag{3}
$$

Sites with $z_i\ge1$ are left uncovered.

For independent retention with probability $p$, the expected score of the singleton grown from $i$ is at most $2D_0 p^m$, where $D_0=(1+a(m+1)L)^m$. Here the starting vertex is supplied for free even if it was not retained. Each branch continuing to depth $k$ requires $k$ distinct additional retained vertices, and the sum of possible outgoing weights at any node is at most $(m+1)L$. Every early stop pays $p^m$, and reaching depth $m$ already costs $p^m$ in probability. This proves the bound by expansion or induction. In particular $\mathbb E[{\bf1}_{i\in U}z_i]\le2D_0p^m$.

## 5. A finite comparison and absorption

Suppose $D_U\le\sum_{i\in U}w_i e_i$ holds for every competitor with $w_i=x+yz_i$ and $4C_0\le x\le y$. Apply this bound to $\rho^F$ for an active block. By (1) and (3), the coefficient multiplying $D_F$ is at most $1+32\epsilon_0 w_i$ for each $i\in F$. Multiplication by $C_0$ costs at most $w_i/2$. Thus

$$
D_U+\frac12\sum_{i\in F}w_i e_i\le
\sum_{i\in U}w_i e_i+32\sum_{j\notin F}d_j(F)w_j e_j .
$$

Sum over all blocks, adding one copy of the original bound. Let $N$ be the number of summands. A covered vertex receives total incoming weight at most $\epsilon_0$ by symmetry and (3), so it saves at least $w_i/4$ in the sum. An uncovered vertex receives at most $L$ and has $w_i\le2yz_i$. With $R=1+64L$, the following replacements therefore give another valid bound.

$$
x'=x(1-1/(4N)),\qquad y'=y(1+R/N).
$$

Larger coefficients are harmless. In particular start with any valid common bound $K\ge4C_0$ on the given finite instance and all subsets. One exists by using the small-block estimate with size equal to the entire instance. Use the coefficients

$$
x_k=4C_0+K\exp(-k/(4N)),\qquad y_k=2K\exp(Rk/N).
$$

They satisfy the one-step comparisons and stay in the required range. After $NT$ steps, for an integer $T$, average over the random restriction of any initial free set $I$. Writing $A$ for the constant in uniform entropic independence, entropy retention gives

$$
p^A D_I \le
\Big[4C_0+K\big(e^{-T/4}+4D_0e^{RT}p^m\big)\Big]\sum_{j\in I}e_j .
$$

There is no circular choice of parameters. Put $H=8(|A|+1)$ and choose $m>H(R+1)+A$ **before** fixing $C_0,a,D_0$. Then put $p=\exp(-T/H)$. After dividing by $p^A$, the two terms multiplying $K$ are at most $(1+4D_0)e^{-T/8}$ in total. Choose $T$ large enough that this is at most $1/2$.

The common bound improves from $K$ to $4C_0/p^A+K/2$. Taking the infimum over valid starting bounds gives the uniform coefficient $8C_0/p^A$. The quantifiers include every feasible pinning. The previously checked amplification and coverage argument now gives the stated worst-start mixing bound.

## Relation to the manuscript

The proof still uses independent random restrictions, the small-block estimate, the marginal entropy bound and the pinned Shao–Shi projection reduction. The auxiliary block refresh is used only to compare inequalities. The sampler is the original random-scan single-site heat bath.

The proof avoids the path coupling, block resolvent and erasure argument in the bounded direct influence proof. The multiplicative estimate in Section 3 of this note uses the Potts agreement factors. The argument therefore does not establish the bounded direct influence corollary for arbitrary laws under its four hypotheses.
