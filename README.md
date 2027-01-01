# Economics and Computation

Research papers by [Kavish Garg](https://github.com/thatkavish). Each paper has a manuscript, a Lean proof project and instructions for reproducing the results.

## Stable menus of public goods

**[Read the paper](papers/stable-menus/paper/main.pdf)** · [TeX source](papers/stable-menus/paper/main.tex) · [Lean statements](papers/stable-menus/analysis/RealChallenge.lean) · [Reproduce the results](papers/stable-menus/README.md)

A town can close a lightly used service and find that many people want it back after other services close. How large must the gap between the minimum usage of an open service and the demand needed to justify a new one be to guarantee a stable choice?

We give a sufficient ratio of order $(\log g)^2$ for $g$ public goods, allowing incomplete rankings. Even if every voter ranks every good, any universal sufficient ratio must exceed $2.766696778137641396$. The existence of a universal constant remains open.

The [proof guide](papers/stable-menus/analysis/README.md) maps the two headline theorems and their supporting claims to Lean. The real analysis project imports the [finite development](papers/stable-menus/lean/STATEMENTS.md). The paper documents the role of AI in the research. The repository makes no claim of external peer review.

## Contact and reuse

[Kavish Garg](https://github.com/thatkavish) directs the research and maintains the Lean formalizations. For questions or corrections, open a GitHub issue with the paper title and the relevant page or theorem.

The original papers, Lean proofs, code and accompanying documentation are available under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE). You may share and adapt this work, including commercially. Credit the contributor, link to [the license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes.

## Repository layout

Each paper lives under `papers/<paper-name>/`. Each proof project pins a Lean toolchain, Lake manifest and Comparator configuration. To cite a particular version, give the paper title and the full Git commit or the versioned record when available. Only the material for that paper is needed to reproduce it.
