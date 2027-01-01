"""Compute exact binary revenues. Run without arguments for the opening example.

Arguments: x_low x_high y_low y_high w_LL w_HL w_LH w_HH.
"""
import argparse
from fractions import Fraction as Q
from itertools import product


def candidates(a, b, c, d):
    """Return eight menus in original price units, larger gap first."""
    t = (d - c) / (b - a)
    # Each offer specifies Pr(X), Pr(Y), payment. Every menu includes exit.
    menus = [
        [(1, 0, b), (0, 1, d), (1, 1, b+d)],
        [(1, 1, a+c)],
        [(1, 0, a), (1, 1, a+d)],
        [(0, 1, c), (1, 1, b+c)],
        [(0, 1, d), (1, 1, b+c)],
        [(1, 1, a+d)],
        [(t, 1, d+a*t), (1, 1, b+c)],
        [(1-t, 0, a*(1-t)), (1, 1, a+d)],
    ]
    # These payments are guaranteed. Seller-favorable ties can pay more.
    table = [
        (0, b, d, b+d),
        (a+c, a+c, a+c, a+c),
        (a, a, a+d, a+d),
        (c, b+c, c, b+c),
        (0, b+c, d, b+c),
        (0, a+d, a+d, a+d),
        (0, b+c, d+a*t, b+c),
        (a*(1-t), a+d, a+d, a+d),
    ]
    return menus, table


def payments(menu, types):
    """Maximize utility, breaking ties toward the highest payment."""
    return tuple(max([(0, 0)] + [(x*u + y*v - p, p) for u, v, p in menu])[1]
                 for x, y in types)


def evaluate(values, weights):
    a, b, c, d = map(Q, values)
    w = tuple(map(Q, weights))
    if not (0 <= a < b and 0 <= c < d):
        raise ValueError("Use two increasing nonnegative values for each good.")
    if len(w) != 4 or min(w) < 0 or sum(w) <= 0:
        raise ValueError("Use four nonnegative weights of positive total mass.")
    swapped = b - a < d - c
    if swapped:
        a, b, c, d = c, d, a, b
        w = (w[0], w[2], w[1], w[3])
    menus, table = candidates(a, b, c, d)
    types = [(a, c), (b, c), (a, d), (b, d)]
    realized = [payments(menu, types) for menu in menus]
    if not all(all(p >= q for p, q in zip(actual, guaranteed))
               for actual, guaranteed in zip(realized, table)):
        raise ArithmeticError("A menu fails its payment guarantee.")

    def revenue(row):
        return sum(weight * price for weight, price in zip(w, row)) / sum(w)

    scores = list(map(revenue, table))
    for n in (6, 8):
        if max(scores[:n]) != max(map(revenue, realized[:n])):
            raise ArithmeticError("The table and the menu revenues disagree.")
    if swapped:
        menus = [[(v, u, p) for u, v, p in menu] for menu in menus]
    return scores, menus


EXAMPLE = (3, 8, 1, 3, 1, 1, 1, 0)


def check():
    """Check missing atoms, zero low values, unequal gaps and label symmetry."""
    expected = [Q(11, 3), 4, 4, Q(11, 3), 4, 4, Q(22, 5), Q(23, 5)]
    if evaluate(EXAMPLE[:4], EXAMPLE[4:])[0] != expected:
        raise ArithmeticError("Opening example failed.")
    for a, c, gap, step in product(range(3), range(3), range(1, 4), range(1, 4)):
        values = (a, a+gap, c, c+step)
        for w in product(range(2), repeat=4):
            if sum(w) == 0:
                continue
            scores, _ = evaluate(values, w)
            flipped, _ = evaluate((c, c+step, a, a+gap), (w[0], w[2], w[1], w[3]))
            for n in (6, 8):
                if max(scores[:n]) != max(flipped[:n]):
                    raise ArithmeticError("Relabeling changed optimal revenue.")
            if gap == step or (a == 0 if gap > step else c == 0):
                if max(scores) != max(scores[:6]):
                    raise ArithmeticError("A deterministic domain failed.")
    scores, _ = evaluate((1, 2, 0, Q(1, 2)), (0, 2, 1, 0))
    if (max(scores[:6]), max(scores)) != (Q(3, 2), Q(5, 3)):
        raise ArithmeticError("Correlated example failed.")
    scores, _ = evaluate((15, 40, 9, 24), (25, 15, 15, 9))
    if (max(scores[:6]), max(scores)) != (24, Q(1671, 64)):
        raise ArithmeticError("Independent example failed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numbers", type=Q, nargs="*", help="integer, decimal or fraction")
    args = parser.parse_args()
    if not args.numbers:
        check()
        print("Catalogue checks passed. Opening example")
    elif len(args.numbers) != 8:
        parser.error("Expected four values and four weights.")
    data = args.numbers or EXAMPLE
    try:
        scores, menus = evaluate(data[:4], data[4:])
    except ValueError as exc:
        parser.error(str(exc))
    print("Table scores", ", ".join(map(str, scores)))
    for label, n in [("Deterministic", 6), ("Unrestricted", 8)]:
        k = max(range(n), key=scores.__getitem__)
        print(f"{label} revenue {scores[k]} (row {k+1})")
        for x, y, p in menus[k]:
            print(f"  Pr(X) = {x}, Pr(Y) = {y}, price = {p}")
    det = max(scores[:6])
    if det:
        print("Revenue gain over deterministic", max(scores)/det-1)


if __name__ == "__main__":
    main()
