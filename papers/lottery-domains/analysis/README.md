# Sharp revenue comparisons for binary values

[Paper](../paper/main.pdf) · [Independent specification](RealChallenge.lean) · [Proof entry point](Sharp.lean) · [Source credits](formalization.yaml)

Start at `Support.Binary.Optimum` in the specification. An optimum has a truthful attaining rule, with seller-favorable ties, and bounds every competitor truthful on the positive atoms. The first five targets cover the [finite results](../lean/README.md), including every deletion in Theorem 6. This project instantiates those results at the reals and adds four more targets.

| Target | Formal guarantee |
|---|---|
| [Sharp.sharp_correlated](Sharp.lean) | A root of the cubic in the stated interval, rational bounds on the factor and `Tight false` at that factor. Arbitrary dependence is allowed. |
| [Sharp.sharp_independent](Sharp.lean) | A positive solution of $q^2+q=1$, rational bounds and `Tight true` at $1+q^5$. |
| [Sharp.simple_sharp](Sharp/Simple.lean) | At every positive root of that quadratic the independent factor is sharp against the better of separate sales and pure bundling. The previous theorem proves existence. |
| [Sharp.simple_optimal](Sharp/Simple.lean) | For any valid weights, five candidate revenues give the greatest revenue attainable by either pricing strategy over **all real prices**. |

## Reading the proof

1. [Model](Sharp/Model.lean) defines `Fits` and `Tight`. A flag of `false` permits all laws. A flag of `true` requires zero determinant. Positive total mass makes this equivalent to independence. The inequalities allow the all-zero table. Each sharpness witness separately has mass one and strictly positive benchmark revenue.
2. [Correlated](Sharp/Correlated.lean) and [Independent](Sharp/Independent.lean) compare the lottery rows with deterministic rows. The first uses rows 2, 3, 5 and 6. The second only needs rows 1–4 and 6. [Simple](Sharp/Simple.lean) uses this fact to prove the stronger comparison.
3. [Extremizers](Sharp/Extremizers.lean) verifies the two explicit distributions from Section 9. [Sharp](Sharp.lean) proves root existence and the decimal brackets by the intermediate value theorem at rational endpoints. It combines the upper bounds and the witnesses using [the exact revenue theorem](../lean/Support/Binary.lean). This gives the comparison of the two economic optima, including existence, on every eligible law.
4. Changing units and interchanging the goods are paper reductions. The specification uses the larger gap as unit and puts it first. No claim of uniqueness of extremizing distributions is needed.

## Reproduce

Keep the adjacent `lean` folder. In a trusted checkout with Lean 4.36.0 and Python 3, run the following from this directory.

~~~sh
sh cache.sh
sh check.sh --external
~~~

The commands fetch the pinned Mathlib modules, build the solution and reference, print [definitions and axiom dependencies](Check.lean), run [four intentional statement mutations](controls.py) and replay the proof export with Lean, con-ron in verified mode and Nanoda. The real specification imports only Mathlib. Its nine proof holes are reference targets. The proof modules have none and never import it.

On Linux the script also compares the two exports with Comparator in a sandbox. This compares prebuilt exports. It does not test the safety of building third-party code or certify the economics, authorship or novelty of the paper. A quick build without the replay is `lake build Sharp`.
