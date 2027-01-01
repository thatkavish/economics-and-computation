# When Do Two Goods Require Lotteries?

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Nine Lean statements](analysis/RealChallenge.lean) · [Proof guide](analysis/README.md) · [Prior work](PRIOR.md) · [Revenue calculator](examples.py)

One risk-neutral buyer values two goods additively. The seller can withhold a good without cost and the buyer can decline for free. Participation and truthful reporting are judged by expected utility. Among utility-maximizing offers we select one with the highest payment.

## An example

The buyer has three equally likely value pairs, $(3,1)$, $(8,1)$ and $(3,3)$. Offering both goods for 4 is optimal among all deterministic mechanisms. A different menu earns 15% more.

| Option | Payment | Types choosing it |
|---|---:|---|
| A 60% chance of good X alone | 1.80 | $(3,1)$ |
| Both goods for sure | 6 | $(8,1)$ and $(3,3)$ |
| Decline | 0 | None |

The high-X buyer gets utility 3 from either paid option and selects the bundle on a tie. The other two buyer types each get utility zero from the option they choose. Revenue averages $(1.8+6+6)/3=4.6$. The [Lean example](lean/Support/Binary/Example.lean) uses prices divided by five, so the optima are $4/5$ and $23/25$.

## What determines whether lotteries are needed?

Each guarantee below allows the seller to choose a different mechanism for each distribution. When a guarantee fails, some distributions on the same domain can still have deterministic optima.

* **Common value set.** For a set $S$ of nonnegative values, all finite joint distributions on $S × S$ have a deterministic optimum precisely when $S$ contains at most two values or $S=\lbrace 0,d,2d\rbrace$ with $d>0$. Every other nonnegative set has a witness on at most three valuation pairs.
* **Two values per good.** Put the good with the larger gap first and normalize the gap to one. Write the two sets as $\lbrace a,a+1\rbrace$ and $\lbrace c,c+t\rbrace$ with $0<t≤1$. Six rows of the paper's table suffice for deterministic revenue. Two additional rows give the optimum with lotteries.
* **Arbitrary correlation.** Every joint distribution on this rectangle has a deterministic optimum exactly when $t=1$ or $a=0$.
* **Independence.** Every product distribution on this rectangle has a deterministic optimum exactly when $t=1$, $a=0$ or $c=0$.

For example, on $\lbrace 1,2\rbrace × \lbrace 0,1/2\rbrace$ all independent laws admit a deterministic optimum. Put weights 2 and 1 on $(2,0)$ and $(1,1/2)$ instead. The best deterministic revenue is $3/2$, while the optimum with lotteries is $5/3$.

## Four types can be essential

Consider $(1,0),(0,1),(2,2),(1,3)$. Every distribution on any three of these types admits a deterministic optimum. With weights $2,2,1,1$ on all four types, the best deterministic menu earns $4/3$ in expectation. Selling the first item for 1, a half chance of the second for $1/2$, or both for 3 earns $3/2$. [Theorem 6](lean/Support/FourTypes.lean) includes all four deletion claims and both optima.

## Sharp gains on binary rectangles

The increase in optimal revenue is measured relative to the specified benchmark. Both maxima are attained with positive benchmark revenue.

| Joint law | Benchmark | Largest increase | Attaining law in Section 9 |
|---|---|---|---|
| Arbitrary | Optimal deterministic mechanism | $ρ/(3-2ρ)$, about 15.0644% | Three occupied corners |
| Independent | Optimal deterministic mechanism | $q^5$, about 9.0170% | All four corners |
| Independent | Better of separate sales and selling only the bundle | The same $q^5$ | The same four corners |

Here $ρ$ is the root of $ρ^3-3ρ+1=0$ between zero and one half, and $q=(\sqrt{5}-1)/2$. The four-type obstruction above lies outside this family because both coordinates take more than two values. The [Lean formalization](analysis/README.md) checks the real extrema and the simple benchmark over **all** real posted prices.

## Try a distribution

Run from this directory with Python 3.10 or later. Supply each good's low and high values followed by the four weights in low-low, high-low, low-high, high-high order. Integers, decimals and fractions are accepted. Each pair of values must be strictly increasing and nonnegative. Weights can be zero and must have positive sum.

~~~sh
python3 -B examples.py
python3 -B examples.py 1 2 0 1/2 0 2 1 0
python3 -B examples.py 15 40 9 24 25 15 15 9
~~~

The first command checks the opening example, all 1,215 equal-weight subset laws on 81 small grids, four-type payment vectors and rational examples within $10^{-12}$ of both sharp factors. The second shows the effect of correlation. The last uses independent values with high probability $3/8$ on each good. The best deterministic revenue is 24 and unrestricted revenue is $1671/64$.

The calculator orders the axes by their gaps and prints the offers in the original order and units. It reports one maximizing row for each class. Each row guarantees the displayed score. A utility tie can make some buyers pay more, and the script checks the optimal scores against actual menu choices. The Lean proofs establish the general bounds. The script checks examples and implements the table separately.

## Reproduce the paper and formal results

~~~sh
sh build-paper.sh
sh lean/check-local.sh
sh analysis/cache.sh
sh analysis/check.sh --external
~~~

The paper needs pdfLaTeX, Latin Modern, the standard LaTeX packages and Python. The build produces `build/main.pdf` and a one-file TeX archive. The [Lean guide](lean/README.md) describes the pinned toolchain, axiom audit, negative controls and Linux sandbox comparison. The [real analysis guide](analysis/README.md) explains the integrated check. Only the two standalone statement files have deliberate proof holes.

Kavish Garg commissioned this investigation and maintains the formalization. The paper describes the AI contribution, prior work and limits of verification. The work has received internal review. Publication priority and independent human review remain open.
