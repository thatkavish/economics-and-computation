# Economics and Computation

Research in economic theory with Lean formalizations, manuscripts and reproducibility instructions. [Kavish Garg](https://github.com/thatkavish) maintains this collection.

## Stable menus of public goods

**[Read the paper](papers/stable-menus/paper/main.pdf)** · [TeX source](papers/stable-menus/paper/main.tex) · [Lean statements](papers/stable-menus/analysis/RealChallenge.lean) · [Reproduce the results](papers/stable-menus/README.md)

A town can close a lightly used service and find that many people want it back after other services close. How large must the gap between the minimum usage of an open service and the demand needed to justify a new one be to guarantee a stable choice?

Choosing one committee and closing underused services gives a sufficient ratio of order $\sqrt g$ for $g$ public goods. Scheduling committees for displaced users improves this to order $(\log g)^2$, allowing incomplete rankings. Even if every voter ranks every good, any universal sufficient ratio must exceed $2.766696778137641396$. The existence of a universal constant remains open.

The [proof guide](papers/stable-menus/analysis/README.md) maps the two headline theorems and their supporting claims to Lean. The real analysis project imports the [finite development](papers/stable-menus/lean/STATEMENTS.md). The paper documents the role of AI in the research. The repository makes no claim of external peer review.

## When do two goods require lotteries?

**[Read the paper](papers/lottery-domains/paper/main.pdf)** · [TeX source](papers/lottery-domains/paper/main.tex) · [Lean statements](papers/lottery-domains/analysis/RealChallenge.lean) · [Try a distribution](papers/lottery-domains/README.md)

Suppose a buyer values two goods at $(3,1)$, $(8,1)$ or $(3,3)$ with equal probability. The best deterministic offer earns 4. Adding a chance of receiving just the first good raises expected revenue to 4.6. Which sets of possible values guarantee that a seller can always do as well with a deterministic offer?

We classify common value sets, identify the effect of independence when each good has two possible values, and give an eight-row table for optimal revenue. The largest possible gain over deterministic sales on these binary rectangles is approximately 15.0644%. With independent values it falls to 9.0170%, even with only separate pricing or selling the pair. The [proof guide](papers/lottery-domains/analysis/README.md) covers both upper bounds and the distributions attaining them. The [calculator](papers/lottery-domains/examples.py) uses the table to display an optimal menu and the gain from lotteries.

## Contact and reuse

Kavish Garg commissioned the investigation, requested formal verification and maintains the Lean development. Codex agents selected the specific problem, developed the mathematical arguments, wrote the proofs and manuscript, and performed internal checks. For questions or corrections, open a GitHub issue with the paper title and the relevant page or theorem.

The original papers, Lean proofs, code and accompanying documentation are available under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE). You may share and adapt this work, including commercially. Credit the contributor, link to [the license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes.

## Repository layout

Each paper lives under `papers/<paper-name>/`. Each proof project pins a Lean toolchain, Lake manifest and Comparator configuration. To cite a particular version, give the paper title and the full Git commit or the versioned record when available. Only the material for that paper is needed to reproduce it.
