# Stable menus in Lean

[Paper](../paper/main.pdf) · [Statement guide](STATEMENTS.md) · [Short reference file](Challenge.lean) · [Solution imports](Walras.lean)

This is the finite core. The [companion project](../analysis/README.md) proves both headline theorems over the reals using this core. It uses Lean 4.36.0 and Std. With elan and Python 3 on the path, run the commands from this directory.

~~~sh
lake build
lake env lean Print.lean
sh check-local.sh
~~~

The local script checks exported proofs with Lean's kernel and Nanoda. Con-ron in verified mode checks the two headline declarations. The [reference](Challenge.lean) deliberately leaves two proofs open, as required for the comparison. The solution never imports the reference module. All solution declarations used by the two proofs depend on at most `propext`, `Classical.choice` and `Quot.sound`.

### Sandboxed comparison

On a Linux host supporting unprivileged user namespaces and bubblewrap, run

~~~sh
sh check-linux.sh
~~~

The script supplies the external kernels in a temporary copy of [comparator.json](comparator.json), leaving the registry configuration unchanged. The comparator tests these two declarations as a single project.

| Compared declaration | Meaning |
|---|---|
| `Walras.Menus.uniform_threshold` | The uniform finite bound in Theorem 1 |
| `Walras.Menus.Lower.numerical_barrier` | The rational necessity bound used in Theorem 2 |

The [committee proof](Walras/Menus/Rate.lean), [schedule](Walras/Menus/Harmonic.lean), [height bound](Walras/Menus/Sharp.lean), [asymptotic formula's finite estimate](Walras/Menus/Log.lean), [completion](Walras/Menus/Completion.lean) and [lower obstruction](Walras/Menus/Barrier.lean) give further details. The printed axiom report covers additional theorems beyond the two targets. Earlier arguments with weaker constants are retained as supporting development.

### Project paths

The project lives in `papers/stable-menus/lean` within the shared repository. The toolchain, manifest and comparison configuration belong to this project. The [Palomar metadata](formalization.yaml) records the source papers, credits, license and scope. [Kavish Garg](https://github.com/thatkavish) maintains the formalization.
