# The two finite Lean statements

For the real inequalities, limits and infinite product, see the [six real statements](../analysis/RealChallenge.lean) and [proof guide](../analysis/README.md).

[Challenge.lean](Challenge.lean) contains a short, independent statement of each theorem. [Comparator](comparator.json) matches them against the proofs imported by [Walras.lean](Walras.lean). The reference file has two intentional proof holes. The solution never imports it. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## How demand is counted

Take the model of [Fish, Gonczarowski and Hart, Definitions 2.1–2.4](https://arxiv.org/pdf/2402.11370#page=8). Put each good into the list U once. Give a voter's listed goods distinct positive integer scores in descending order of preference and assign zero to unlisted goods. Each occurrence in the voter list P counts separately. The voter chooses the highest-ranked acceptable offer or abstains.

The predicate `wants` tests whether a candidate has positive score and beats every good on a given list. The function `demand` counts the voters passing that test. The returned menu N has no duplicates. For an offered good x, testing x against N with x removed counts its current users. For an absent good, testing it against N counts how many would switch to it or begin using it if it alone were added. The empty menu is allowed.

## A sufficient condition for every profile

[Walras.Menus.uniform_threshold](Walras/Menus/Uniform.lean) takes integers $t\ge 2$ and $u\ge 0$. Let $g$ be the length of U. For $g>0$ put $K=1+\lfloor\log_2(2g)\rfloor$. Lean takes $K=1$ at $g=0$. If

$$
u>\left\lfloor\frac{2613 K^2(t-1)}{1000}\right\rfloor,
$$

a menu exists in which each offered good gets at least t users and each omitted good would get fewer than u. For example, with 100 goods and $t=2$, $K=8$ gives the sufficient condition $u\ge168$.

The proof combines a [finite committee estimate](Walras/Menus/Rate.lean) with [a schedule for replacing lost offers](Walras/Menus/Harmonic.lean). Its [second finite bound](Walras/Menus/Log.lean) is available in the same development. Comparator targets the uniform formula above. The companion project checks the asymptotic guarantee. No polynomial runtime bound is claimed.

The formal upper bound also allows repeated goods in U, in which case their repetitions contribute to g. It allows arbitrary natural scores, with only unique positive winners counted for service and only strict improvements counted for objections. Under tied preferences this convention can differ from assigning every tie to one winner.

## A necessary condition even for complete rankings

[Walras.Menus.Lower.numerical_barrier](Walras/Menus/Barrier.lean) concerns a candidate universal rational threshold $a/b$ with $a\ge0$ and $b>0$. The hypothesis `CompleteClaim a b` requires stable menus for **every** finite profile of complete strict rankings whenever $t\ge2$, $u\ge1$ and

$$
a(t-1)\le b(u-1).
$$

Here the goods list enumerates the entire goods type exactly once. All scores are positive and distinct within each ballot. The conclusion is the strict integer inequality

$$
10^{18}a>2766696778137641396\,b.
$$

Thus every rational candidate at or below 2.766696778137641396 fails. The proof uses a [three-copy recursion](Walras/Menus/Lower.lean), [completion of ballots](Walras/Menus/Completion.lean) and replication to handle denominators. The numerical comparison already follows at depth six. The theorem leaves open whether any fixed ratio suffices.

## Provenance and review

The construction builds on [Fish's nine-good example](https://arxiv.org/pdf/2606.16989#page=11) and on committee work by [Song, Nguyen and Lin](https://doi.org/10.1137/1.9781611978971.175) and [Charikar, Ramakrishnan and Wang](https://arxiv.org/pdf/2606.14666v2#page=6). The solution proves the committee estimate within Lean. The [one-committee comparison](../analysis/StableMenus/OneCommittee.lean) also uses the first-choice reduction of Fish, Gonczarowski and Hart and the pruning argument in Fish's WithContextUpper trial 1. The original contributions claimed here concern the stable-menu bounds.

Kavish Garg commissioned the investigation, requested formal verification and maintains the formalization. A coordinating Codex agent selected the stable-menu problem and initial references. Codex agents developed the arguments and Lean proofs, reviewed the statement translation and prepared the exposition. This is an internal review. A successful kernel comparison verifies the formal claims. Novelty and fidelity to the economic question still require mathematical judgment.
