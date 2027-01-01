"""Reproduce the paper's numerical examples with the Python standard library.

Run from any directory. This is a cross-check of examples, separate from Lean.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial

if not __debug__:
    raise SystemExit("Run Python without -O so that all assertions are active.")


def sufficient(g, t, n):
    """Equation (3), before taking the floor."""
    assert g >= 1 and t >= 2 and 2**n > g+1
    harmonic = sum(Q(1, i) for i in range(1, n+1))
    return Q(4911, 4000)*(t-1)*Q(2**n, 2**n-1-g)*n*(n+harmonic)


def check_upper():
    g = 2**20
    k = (2*g).bit_length()
    assert k == 22 and 2613*k**2//1000+1 == 1265
    assert 862 < sufficient(g, 2, 23) < 863
    assert sum(Q(1, i) for i in range(1, 11))/10 < Q(2929, 10000)
    assert Q(4911,4000)*Q(4,3)*Q(10,9)**2*Q(12929,10000) < Q(2613,1000)
    assert all((2**k-1)//2 <= 2*k*k for k in range(1,9))
    assert sum(Q(5,2)**i/factorial(i) for i in range(12)) > Q(10**6,82089)
    assert Q(7,2)*(1+Q(4911,1000)*Q(82089,10**6)) == Q(49109867765,10**10)
    print("At 2^20 goods and t=2 the sufficient thresholds are 1265 and 863.")


def check_lower():
    m = T = U = 1
    table = [(3,1,2), (27,3,8), (2187,81,224), (14348907,177147,490112)]
    for i in range(6):
        m,T,U = 3*m*m,m*T,(m+1)*U
        if i < len(table):
            assert (m,T,U) == table[i]
        assert m == 3**(2**(i+1)-1)
    assert Q(U,T) == Q(4343832630428277249217783808,1570042899082081611640534563)
    assert 10**18*U > 2766696778137641396*T
    assert Q(223,81) > Q(8,3)
    print("All four table rows and the exact depth-six obstruction agree.")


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
    goods = set(range(9))
    completed = [a + tuple(sorted(goods-set(a))) for a in ballots]
    for profile in (ballots,completed):
        def counts(menu):
            return Counter(next((x for x in a if x in menu),None) for a in profile)
        for mask in range(1<<9):
            menu = {j for j in goods if mask & (1<<j)}
            chosen = counts(menu)
            assert any(chosen[j] < 4 for j in menu) or any(
                counts(menu | {j})[j] >= 8 for j in goods-menu)
    print("All 512 menus fail at t=4 and u=8, for short lists and one strict completion.")


if __name__ == "__main__":
    check_upper()
    check_lower()
    check_nine()
