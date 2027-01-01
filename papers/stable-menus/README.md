# Stable Menus of Public Goods
## A Polylogarithmic Upper Bound and a Stronger Lower Bound

[Kavish Garg](https://github.com/thatkavish) · Research direction and formalization maintenance · [CC BY 4.0](../../LICENSE)

[Manuscript](paper/main.pdf) · [Source](paper/main.tex) · [Lean reference statements](lean/Challenge.lean) · [Proof guide](lean/STATEMENTS.md)

Let $t\ge 2$ be the minimum number of users of each offered good, and let $u$ be the entry threshold. Adding one omitted good must attract fewer than $u$ users. We study how the sufficient ratio $(u-1)/(t-1)$ depends on the number $g$ of goods.

- **Theorem 1.** Put $K=1+\lfloor\log_2(2g)\rfloor$. Every strict, possibly incomplete profile has a stable menu when $u>\lfloor 2.613 K^2(t-1)\rfloor$. Section 4 gives two further finite bounds.
- **Theorem 2.** Every universally sufficient ratio exceeds $2.766696778137641396$, even for complete rankings. A 27-good example already rules out $8/3$.

The [original model](https://arxiv.org/abs/2402.11370) and [Fish's subsequent bounds](https://arxiv.org/abs/2606.16989) motivate the comparison. The upper proof schedules committees for voters displaced by closures. The lower proof extends the cyclic nine-good construction from Fish's experiments. See Sections 2, 5 and 6 for the sources of the methods.

### Reproduction

Run from this directory using Python 3.10 or later. The manuscript uses standard pdfLaTeX packages including Latin Modern, AMS, geometry, booktabs, xcolor and hyperref. The build disables shell escape.

~~~sh
python3 -B examples.py
sh build-paper.sh
(cd lean && sh check-local.sh)
~~~

[examples.py](examples.py) checks the displayed numbers using exact arithmetic and examines all 512 menus in the nine-good example. The build creates `build/main.pdf` and a ZIP containing only `main.tex`. The Lean check uses the pinned Lean 4.36.0 toolchain with its bundled tools. See the [Lean README](lean/README.md) for the sandboxed Linux comparison.

### Scope

The finite theorems are formalized. The asymptotic interpretation, the limit of the product, the historical comparison, and the correspondence of the formal definitions to the economic setting are explained in the paper. No bound on the running time of the committee search is claimed.
