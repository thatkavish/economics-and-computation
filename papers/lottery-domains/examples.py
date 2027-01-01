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


def posted_sales(values, weights):
    """Return (revenue, prices) for separate sales and (revenue, price) for bundling."""
    a, b, c, d = map(Q, values)
    w = tuple(map(Q, weights))
    mass = sum(w)

    def best(v):
        # Raise any price to the next valuation without losing a buyer.
        return max((p * sum(m for x, m in zip(v, w) if x >= p) / mass, p)
                   for p in set(v))

    x, px = best((a, b, a, b))
    y, py = best((c, c, d, d))
    return (x + y, (px, py)), best((a+c, b+c, a+d, b+d))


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
    (sep, _), (bundle, _) = posted_sales((a, b, c, d), w)
    if sep != max(scores[:4]) or max(sep, bundle) != max(sep, scores[5]):
        raise ArithmeticError("Posted prices disagree with the five-row benchmark.")
    for n in (6, 8):
        if max(scores[:n]) != max(map(revenue, realized[:n])):
            raise ArithmeticError("The table and the menu revenues disagree.")
    if swapped:
        menus = [[(v, u, p) for u, v, p in menu] for menu in menus]
    return scores, menus


EXAMPLE = (3, 8, 1, 3, 1, 1, 1, 0)


def check_sharpness():
    """Use rational points within 10^-12 of the two sharp revenue ratios."""
    eps = Q(1, 10**12)
    q, p = Q("0.618033988749"), Q("0.347296355333")
    q_hi, p_hi = q + eps, p + eps
    if not (q*q + q < 1 < q_hi*q_hi + q_hi and
            p**3 - 3*p + 1 > 0 > p_hi**3 - 3*p_hi + 1):
        raise ArithmeticError("Root brackets failed.")
    independent = 1 + q_hi**5
    correlated = 1 + p_hi/(3-2*p_hi)

    def near(values, weights, upper):
        scores, _ = evaluate(values, weights)
        det = max(scores[:6])
        if det != max(*scores[:4], scores[5]) or scores[7] != max(scores):
            raise ArithmeticError("Unexpected maximizing rows.")
        if not 0 < upper - scores[7]/det < eps:
            raise ArithmeticError("Revenue ratio missed its target.")

    # Independent high probabilities q/(1+q). evaluate normalizes these weights.
    near((q, q+1, q*q, q*q+q), (1, q, q, q*q), independent)
    a, c, t = (1-2*p)/(p*(2-p)), p/(2-p), (1-p)/(2-p)
    near((a, a+1, c, c+t), (p, 1-2*p, p, 0), correlated)
    return independent, correlated


def check_four_types():
    """Replay the two menus and the deterministic payment vectors on each triple."""
    A, B, H, L = (1, 0), (0, 1), (2, 2), (1, 3)
    types = (A, B, H, L)
    half = Q(1, 2)
    pure = payments([(1, 1, 4)], types)
    mixed = payments([(1, 0, 1), (0, half, half), (1, 1, 3)], types)
    totals = [sum(m*p for m, p in zip((2, 2, 1, 1), row)) for row in (pure, mixed)]
    if totals != [8, 9]:
        raise ArithmeticError("Four-type revenues failed.")
    triples = {
        (A, B, H): [(0, 0, 4), (1, 1, 3)],
        (A, B, L): [(1, 0, 4), (1, 1, 2)],
        (A, H, L): [(0, 4, 4), (1, 3, 3), (1, 1, 4)],
        (B, H, L): [(0, 4, 4), (1, 2, 2), (1, 3, 1)],
    }
    for reports, rows in triples.items():
        for row in rows:
            menu = [(x, y, 1) for (x, y), pay in zip(reports, row)
                    if x+y == 1 and pay]
            menu.append((1, 1, max(row)))
            if payments(menu, reports) != row:
                raise ArithmeticError("Triple payment vector failed.")


def check():
    """Check missing atoms, zero low values, unequal gaps and label symmetry."""
    independent, correlated = check_sharpness()
    check_four_types()
    # Make each of four distinct bundle prices uniquely optimal in turn.
    for idx, (x, y) in enumerate(((1, 2), (5, 2), (1, 4), (5, 4))):
        w = [1, 1, 1, 1]
        w[idx] = 20
        (_, prices), (_, price) = posted_sales((1, 5, 2, 4), w)
        if prices != (x, y) or price != x+y:
            raise ArithmeticError("Wrong separate or bundle prices.")
    expected = [Q(11, 3), 4, 4, Q(11, 3), 4, 4, Q(22, 5), Q(23, 5)]
    if evaluate(EXAMPLE[:4], EXAMPLE[4:])[0] != expected:
        raise ArithmeticError("Opening example failed.")
    for a, c, gap, step in product(range(3), range(3), range(1, 4), range(1, 4)):
        values = (a, a+gap, c, c+step)
        for w in product(range(2), repeat=4):
            if sum(w) == 0:
                continue
            scores, _ = evaluate(values, w)
            if max(scores) > correlated * max(scores[:6]):
                raise ArithmeticError("Correlated bound failed.")
            if w[0]*w[3] == w[1]*w[2] and max(scores) > independent * max(*scores[:4], scores[5]):
                raise ArithmeticError("Independent posted-price bound failed.")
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
