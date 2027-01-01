"""Reproduce the paper's numerical examples with the Python standard library.

Run from any directory. This is a cross-check of examples, separate from Lean.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt

if not __debug__:
    raise SystemExit("Run Python without -O so that all assertions are active.")

C = Q(4911, 1000)


def sufficient(g, t, n):
    """Equation (3), before taking the floor."""
    assert g >= 1 and t >= 2 and 2**n > g+1
    harmonic = sum(Q(1, i) for i in range(1, n+1))
    return C/4*(t-1)*Q(2**n, 2**n-1-g)*n*(n+harmonic)


def compare(g, t):
    """Integer entry thresholds, with witnesses k for the committee and n for (3)."""
    T = t - 1
    # Fish, WithContextUpper trial 1, with the two separate floors from the proof.
    fish = 1 + g*T//2 + ((g+1).bit_length()-1)*T
    # Compare using the earlier k denominator. The minimum is adjacent to sqrt(Cg).
    root = isqrt(int(C*g))
    committee, k = min((1 + int((j + C*g/j)*T), j) for j in (root, root+1))
    # Begin at the least admissible height. Every B_n exceeds CT n^2/4.
    n = (g+1).bit_length()
    best = sufficient(g, t, n), n
    while C*T*(n+1)**2/4 < best[0]:
        n += 1
        best = min(best, (sufficient(g, t, n), n))
    uniform = 1 + 2613*(2*g).bit_length()**2*T//1000
    return fish, committee, k, 1 + int(best[0]), best[1], uniform


def check_upper():
    print("g,t,Fish,one_committee,k,eq3,height,uniform")
    for g, t, expected in [
        (600, 11, (3091, 1086, 54, 2608, 12, 3162)),
        (1000, 2, (510, 141, 70, 295, 13, 317)),
        (10000, 2, (5014, 444, 221, 450, 16, 588)),
        (2**20, 2, (524309, 4539, 2269, 863, 23, 1265)),
    ]:
        result = compare(g, t)
        assert result == expected, (g, t, result)
        print(g, t, *result, sep=",")
    assert 2607 < sufficient(600, 11, 12) < 2608
    assert 862 < sufficient(2**20, 2, 23) < 863
    assert sum(Q(1, i) for i in range(1, 11))/10 < Q(2929, 10000)
    assert Q(4911,4000)*Q(4,3)*Q(10,9)**2*Q(12929,10000) < Q(2613,1000)
    assert all((2**k-1)//2 <= 2*k*k for k in range(1,9))
    assert sum(Q(5,2)**i/factorial(i) for i in range(12)) > Q(10**6,82089)
    assert Q(7,2)*(1+Q(4911,1000)*Q(82089,10**6)) == Q(49109867765,10**10)


def check_lower():
    m = T = U = 1
    table = [(3,1,2), (27,3,8), (2187,81,224), (14348907,177147,490112)]
    for depth in range(1, 7):
        m,T,U = 3*m*m,m*T,(m+1)*U
        if depth <= len(table):
            assert (m,T,U) == table[depth-1]
        # At t=82, replication rules out all u through floor(81/T) times U.
        if depth in (2, 3):
            assert 1 + (81//T)*U == {2: 217, 3: 225}[depth]
        assert m == 3**(2**depth-1)
    assert Q(U,T) == Q(4343832630428277249217783808,1570042899082081611640534563)
    assert Q(2766696778137641396, 10**18) < Q(U,T)
    assert Q(U*(m+2), T*m) < Q(2766696778137641397, 10**18)
    assert Q(223,81) > Q(8,3)
    print("Lower bounds 217 and 225 at t=82, table rows and product enclosure agree.")


def cyclic_step(ballots, width):
    return [
        tuple(i*width+x for x in a) + tuple(((i+1)%3)*width+x for x in b)
        for i in range(3) for a,b in product(ballots, repeat=2)
    ]


def check_nine():
    ballots = cyclic_step(cyclic_step([(0,)],1),3)
    rename = lambda x: x//3 + 3*(x%3)
    relabelled = Counter(tuple(map(rename, a)) for a in ballots)
    assert relabelled == Counter((i,(i+3)%9,j,(j+3)%9)
                                for i in range(9) for j in ((i+1)%9,(i+4)%9,(i+7)%9))
    # Fish, WithContextLower turn 5, call 0013. Use one copy of each ballot.
    offsets = [(0,3,7,1,4), (0,3,1,4,7), (0,3,4,7)]
    fish = [tuple((i+x)%9 for x in a) for a in offsets for i in range(9)]
    assert Counter(a[:4] for a in fish) == relabelled
    goods = set(range(9))
    completed = [a + tuple(sorted(goods-set(a))) for a in ballots]
    for profile in (fish, ballots, completed):
        def counts(menu):
            return Counter(next((x for x in a if x in menu),None) for a in profile)
        for mask in range(1<<9):
            menu = {j for j in goods if mask & (1<<j)}
            chosen = counts(menu)
            assert any(chosen[j] < 4 for j in menu) or any(
                counts(menu | {j})[j] >= 8 for j in goods-menu)
    print("All 512 menus fail at t=4 and u=8 for Fish's lists, their prefixes and a completion.")


if __name__ == "__main__":
    check_upper()
    check_lower()
    check_nine()
