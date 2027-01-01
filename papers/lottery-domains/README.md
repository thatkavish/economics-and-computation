# When Do Two Goods Require Lotteries?

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Four Lean statements](lean/Challenge.lean) · [Proof guide](lean/README.md) · [Revenue calculator](examples.py)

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

## Try a distribution

Run from this directory with Python 3.10 or later. Supply each good's low and high values followed by the four weights in low-low, high-low, low-high, high-high order. Integers, decimals and fractions are accepted. Each pair of values must be strictly increasing and nonnegative. Weights can be zero and must have positive sum.

~~~sh
python3 -B examples.py
python3 -B examples.py 1 2 0 1/2 0 2 1 0
python3 -B examples.py 15 40 9 24 25 15 15 9
~~~

The first command checks the opening example and all 15 nonempty subsets of four types on 81 small grids with equal weights on the chosen types. The second shows the effect of correlation. The last uses independent values with high probability $3/8$ on each good. The best deterministic revenue is 24 and unrestricted revenue is $1671/64$.

The calculator orders the axes by their gaps and prints the offers in the original order and units. It reports one maximizing row for each class. Each row guarantees the displayed score. A utility tie can make some buyers pay more, and the script checks the optimal scores against actual menu choices. The Lean proofs establish the general bounds. The script checks examples and implements the table separately.

## Reproduce the paper and formal results

~~~sh
sh build-paper.sh
sh lean/check-local.sh
~~~

The paper needs pdfLaTeX, Latin Modern, the standard LaTeX packages and Python. The build produces `build/main.pdf` and a one-file TeX archive. The [Lean guide](lean/README.md) describes the pinned toolchain, axiom audit, negative controls and Linux sandbox comparison. Only the independent reference uses intentional proof holes.

Kavish Garg commissioned this investigation and maintains the formalization. The paper describes the AI contribution, prior work and limits of verification. The work has received internal review. Publication priority and independent human review remain open.
