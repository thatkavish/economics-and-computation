# Stable Menus of Public Goods
## A Polylogarithmic Upper Bound and a Stronger Lower Bound

[Kavish Garg](https://github.com/thatkavish) · Research direction and formalization maintenance · [CC BY 4.0](../../LICENSE)

[Manuscript](paper/main.pdf) · [Source](paper/main.tex) · [Lean reference statements](analysis/RealChallenge.lean) · [Proof guide](analysis/README.md) · [Finite core](lean/STATEMENTS.md)

Let $t\ge 2$ be the minimum number of users of each offered good, and let $u$ be the entry threshold. Adding one omitted good must attract fewer than $u$ users. We study how the sufficient ratio $(u-1)/(t-1)$ depends on the number $g$ of goods.

- **Theorem 1.** Put $K=1+\lfloor\log_2(2g)\rfloor$. Every strict, possibly incomplete profile has a stable menu when $u>\lfloor 2.613 K^2(t-1)\rfloor$. The normalized coefficient for the second bound in Section 4 converges to $4911/4000$.
- **Theorem 2.** Even for complete rankings, any universally sufficient real threshold is at least the product in Section 7, which lies strictly between $2.766696778137641396$ and $2.766696778137641397$. A 27-good example already rules out $8/3$.

The [original model](https://arxiv.org/abs/2402.11370) and [Fish's subsequent bounds](https://arxiv.org/abs/2606.16989) motivate the comparison. The upper proof schedules committees for voters displaced by closures. The lower proof extends the cyclic nine-good construction from Fish's experiments. See Sections 2, 5 and 6 for the sources of the methods.

### Reproduction

Run from this directory using Python 3.10 or later. The manuscript uses standard pdfLaTeX packages including Latin Modern, AMS, geometry, booktabs, xcolor and hyperref. The build disables shell escape.

~~~sh
python3 -B examples.py
sh build-paper.sh
(cd lean && sh check-local.sh)
(cd analysis && sh cache.sh && sh check.sh --external)
~~~

[examples.py](examples.py) checks the displayed numbers using exact arithmetic and examines all 512 menus in the nine-good example. The build creates `build/main.pdf` and a ZIP containing only `main.tex`. Both projects use Lean 4.36.0. The analysis project also downloads the pinned Mathlib dependencies. See the [Lean README](lean/README.md) for the sandboxed Linux comparison.

### Scope

Both headline theorems are formalized over the reals. The [choice proof](analysis/StableMenus/Choice.lean) connects the demand calculation to voter behavior. Historical comparisons and attribution require source review. No bound on the running time of the committee search is claimed.
