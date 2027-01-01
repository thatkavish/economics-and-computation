# When Do Two Goods Require Lotteries?

[Paper](../paper/main.pdf) · [Five reference statements](Challenge.lean) · [Proof entry point](Support.lean) · [Sources and attribution](formalization.yaml)

The seller knows a joint distribution of values for two goods. A single risk-neutral buyer has additive values and may walk away. The question is which sets of possible values guarantee that some deterministic auction earns as much as any randomized auction, for **each** law. The seller may tailor the auction to the law.

## Reading the statements

Lean 4.36.0 and its standard library suffice. The statements use a linearly ordered field with compatible order and field operations. The model permits correlated values, repeated records and zero weights.

| Paper | Declaration | Guarantee |
|---|---|---|
| Theorem 1 | [Support.classification](Support.lean) | For a common nonnegative value set, every finite law admits a deterministic optimum exactly for at most two levels or a subset of {0,d,2d} with d positive. Otherwise a lottery strictly improves on all deterministic auctions for some law with at most three atoms. |
| Theorem 2 | [Support.Binary.exact_binary](Support/Binary.lean) | On {a,a+1} × {c,c+t} with nonnegative a and c and 0 < t ≤ 1, six payment vectors give the exact deterministic optimum. Including two more gives the unrestricted optimum. |
| Corollary 3 | [Support.Binary.universal_binary](Support.lean) | A deterministic optimum exists for every joint law on this rectangle exactly if a = 0 or t = 1. |
| Corollary 5 | [Support.Binary.universal_product](Support.lean) | For every product law on that rectangle a deterministic optimum exists exactly if a = 0, c = 0 or t = 1. |
| Theorem 6 | [Support.FourTypes.four_are_necessary](Support/FourTypes.lean) | All four triples are safe under every law, but weights (2,2,1,1) on all four points give optimal totals 8 and 9. |

[Example 4](Support/Binary/Example.lean) is a further corollary checked by the local replay. At a = 3/5, c = 1/5 and t = 2/5, put probability 1/3 on each corner except the high-high one. The proof of `Support.Binary.fifteen_percent` establishes both optimal revenues, 4/5 and 23/25, and the 15% gain. Multiplying prices and values by five gives the opening example in the paper.

The [reference module](Challenge.lean) imports only Std. Its five intentional proof holes define the [Comparator targets](comparator.json). Each has a proof with the same name and type in the solution. The solution imports no reference file.

## Economics and scope

* `Offer` specifies two marginal probabilities and an expected transfer. Each probability lies between zero and one, and either good can be withheld. With one additive buyer the marginals suffice. Deterministic allocations have each marginal equal to zero or one.
* `Truthful` requires feasibility, nonnegative utility at the designated report and no profitable deviation. `active` selects the positive-weight types. A competitor need only obey the constraints on that set. The constructed winners are truthful on the entire plane. `SellerTies` chooses a highest payment among utility ties, including the option to decline.
* `revenue` sums weighted payments. For positive total mass, division by that mass gives expected revenue. The all-zero list of weights also satisfies the formal bounds.
* The [binary catalogue](Support/Binary/Statement.lean) orders entries low-low, high-low, low-high, high-high. The list `det` contains the six deterministic rows. The unrestricted list prepends `mix`, the two additional rows. Each row guarantees its stated payments. Resolving indifference can raise a particular payment, but the maximum weighted score in each class equals an attainable optimum.
* The classification quantifies over arbitrary sets and finitely supported laws. Extending the conclusion to arbitrary real probability laws uses the observation that the positive cases have finite domains and the negative cases already have finite witnesses. This observation, exchanging goods and changing the unit of value to normalize the larger gap are outside Lean.

### Independence

Let the four weights in the paper’s table be $L,I,J,E$ in low-low, high-low, low-high, high-high order. Write $W=L+I+J+E$. The hypothesis in Corollary 5 is $LE=IJ$. The auxiliary theorem [`Support.Binary.product_marginals_iff`](Support.lean) equates this condition with all four identities obtained by multiplying each entry by $W$ and the corresponding marginal totals by one another. For example,

$$
WL=(L+J)(L+I),\qquad WE=(I+E)(J+E).
$$

For $W>0$ divide by $W^2$ to obtain the factorization of each joint probability. This includes zero marginals. If $W=0$ all four nonnegative weights vanish. The algebraic criterion still applies and every revenue is zero, although the weights no longer define a probability distribution.

The two binary criteria differ when $a>0$, $c=0$ and $t<1$. [Check.lean](Check.lean) tests both conclusions on the same rectangle $\{1,2\}\times\{0,1/2\}$ and checks the all-zero table.

## Proof guide

1. [Menus](Support/Menu.lean) implement participation and payment-favoring ties. [Completion](Support/Average.lean) extends supported outcomes to the entire plane without losing revenue and preserves deterministic allocations when required.
2. [Rent bounds](Support/Bounds.lean), [a mixture](Support/Mixture.lean) and [nine posted menus](Support/Prices.lean) yield a pointwise payment comparison. [Positive.lean](Support/Positive.lean) then chooses a deterministic menu by averaging. The same proof covers binary and equally spaced common sets. [Negative.lean](Support/Negative.lean) supplies crossing pairs and a three-type witness for narrow spacing.
3. The binary [incentive reduction](Support/Binary/Reduce.lean) and [vertex argument](Support/Binary/Wedge.lean) yield the [two upper bounds](Support/Binary/Upper.lean). [Implementation](Support/Binary/Implement.lean) constructs feasible menus. If a = 0 or t = 1 the lottery rows repeat deterministic entries. Otherwise the weights (0,2a,1,0) give a strict gain from the first lottery row.
4. For product laws, Corollary 3 handles $a=0$ or $t=1$. When $c=0$, the paper uses the [marginal mechanism argument of Hart and Nisan, Lemma 8](https://arxiv.org/pdf/1204.1846v3#page=19). The Lean proof in [Support.lean](Support.lean) compares the table scores directly. The determinant identity makes the two comparisons $I$ versus $aL$ and $E$ versus $aJ$ agree weakly, without conditioning on a zero-mass event. For each lottery row, either row 1 or row 3 does at least as well. If both low values are positive and $t<1$, the product weights $(t,at,c,ac)$ make row 7 strictly better than every deterministic row.

The proof of Theorem 1 gives a counterexample with at most three atoms when determinism fails. The argument in the paper that three can be necessary is a further deduction from Corollary 3. The product-law example in Section 4 is a paper deduction. The [integrated real project](../analysis/README.md) proves the sharp worst-case product and correlated bounds over all binary rectangles.

## Reproduction

Run from this directory in a trusted checkout with Python 3 and the pinned Lean toolchain, including leanexport, leanchecker, con-ron and Nanoda.

~~~sh
sh check-local.sh
~~~

This builds the declarations, checks [specializations and axiom dependencies](Check.lean), and invokes [six negative controls](controls.py). Lean must reject replacing the disjunction in Corollary 3 by a conjunction, dropping the lottery rows from Theorem 2, removing independence from Corollary 5 dropping its c = 0 case, changing the four-type unrestricted optimum or duplicating one triple to omit another. Lean, Nanoda and con-ron replay the five main results, the marginal identities and Example 4. To repeat the checks from fresh source files in a temporary directory, run `python3 -B rebuild.py`.

On Linux with bubblewrap and user namespaces enabled, also run `sh check-linux.sh` for sandboxed source comparison of the five configured statements. The kernel replays alone do not establish agreement with the economic interpretation or priority.
