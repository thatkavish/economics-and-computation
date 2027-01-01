# Stable menus over the reals

[Paper](../paper/main.pdf) · [Read the six statements](RealChallenge.lean) · [Proofs](StableMenus.lean) · [Axiom checks](Check.lean)

The two theorems on page 1 are formalized in Lean 4.36.0. The [finite core](../lean/README.md) works with natural numbers and the Lean standard library. This project imports that core and a [pinned Mathlib revision](lakefile.toml) for the real statements and limits. It uses the same ballots, quotas and demand function throughout.

## Read the claims

The reference file imports only Mathlib. Its six intentional proof holes are the specifications in [comparator.json](comparator.json). The solution does not import either reference file. All statements below are in `Walras.Menus.Analysis`.

| Statement | What Lean proves |
|---|---|
| [uniform_real](StableMenus/Theorems.lean) | The finite formula in Theorem 1 with real base-two logarithm, floor and exact coefficient 2613/1000. |
| [asymptotic_threshold](StableMenus/Upper.lean) | For every positive ε and all sufficiently large g, a ratio of at least (4911/4000 + ε)(log₂ g)² guarantees a stable menu. The cutoff depends only on ε. |
| [product_bounds](StableMenus/Theorems.lean) | The infinite product converges and lies strictly between 2.766696778137641396 and 2.766696778137641397. This is unconditional. |
| [product_barrier](StableMenus/Theorems.lean) | If a real c guarantees stability on all complete strict profiles at ratios at least c, then c is at least the product. |
| [counterexample_below](StableMenus/Theorems.lean) | For each real c below the product, a finite complete strict profile and integer quotas have ratio at least c and admit no stable menu. |
| [committee_comparison](StableMenus/OneCommittee.lean) | For strict, possibly incomplete rankings and $k>0$, the ratio $k+4.911g/k$ suffices by protecting popular first choices, choosing at most $k$ further goods and pruning. |

The same module proves the $k+1$ denominator refinement in `one_committee` and the explicit $2\sqrt{4.911g}$ bound in `sqrt_comparison`. These results use the committee lemma and work independently of the recursive schedule. All three appear in [Check.lean](Check.lean).

## How the proof matches the paper

| Paper | Main checks |
|---|---|
| §§1–2 | [Choice](StableMenus/Choice.lean) encodes ordered ballots and proves that the two demand tests count the actual choices of voters under strict rankings. [Auxiliary](StableMenus/Auxiliary.lean) proves Lemma 3 with a duplicate-free committee, and equation (2) for every positive real allowance. |
| §3 | [LastLoss](StableMenus/LastLoss.lean) proves Lemma 4, the real budget for every prefix, and the blocks, covers and costs in the diagram. |
| §4 | [Height](StableMenus/Height.lean) identifies the integer threshold with the floor of (3), proves (4) and the unrounded estimates. [Upper](StableMenus/Upper.lean) proves the normalized coefficient tends to 4911/4000. |
| §5 | The finite core proves the [cubical parity argument](../lean/Walras/Menus/Cube.lean), [prefix weighting](../lean/Walras/Menus/Prefix.lean) and [committee bound](../lean/Walras/Menus/Rate.lean). [Residual](StableMenus/Residual.lean) checks the logarithmic inequality, Taylor certificate and rounding used in the paper. |
| §6 | [Auxiliary](StableMenus/Auxiliary.lean) chooses one complete profile before all replications and quotas. [Nine](StableMenus/Nine.lean) verifies the 27 ballots, relabeling and failure for all menus in the nine-good example. |
| §7 | [Examples](StableMenus/Examples.lean) checks the finite witnesses and table entries. [Model](StableMenus/Model.lean) handles arbitrary real thresholds. [Product](StableMenus/Product.lean) identifies partial products and bounds their tails. [Frontier](StableMenus/Frontier.lean) proves the exact, unattained supremum for the stated replication ratios. |

The product describes the displayed construction. Whether any fixed ratio guarantees stability remains open. The formal proofs make no claim about research priority, the contents of external experiment logs or the running time of the grid search. The source credits and scope appear in [formalization.yaml](formalization.yaml).

## Reproduce

Keep the adjacent `lean/` directory. From this directory, with elan and Python 3 available, run

~~~sh
sh cache.sh
sh check.sh --external
~~~

The first command fetches the pinned Mathlib cache for the imports used here. The second builds the solution and the reference independently, prints axiom reports and replays the listed solution proofs through the Lean kernel. The external option also runs con-ron in verified mode and Nanoda. For a quick check after caching, run `lake build` and `lake env lean Check.lean`.

On Linux with working bubblewrap and user namespaces, the script also compares the two locally generated exports. Export comparison trusts the build that generated the files. The core's sandboxed source comparison is a separate check. No registration or external editorial review is implied by these local tests.
