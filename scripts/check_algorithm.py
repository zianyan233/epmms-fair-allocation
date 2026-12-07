"""Exact finite regressions for the analytic proof, including ties, zeroes and padding."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from random import Random
from ordered_algorithm import DEFAULT, ordered_allocation, epistemic_allocation, value


def check_certificates(rows, actual, certificates, beta):
    assert sorted(g for bundle in actual for g in bundle) == list(range(len(rows[0])))
    assert len(actual) == len(certificates) == len(rows)
    for i, row in enumerate(rows):
        assert len(certificates[i]) == len(rows)
        assert actual[i] == certificates[i][i]
        check(row, i, certificates[i], beta)


def check(row, i, allocation, beta):
    m = len(row)
    assert sorted(g for bundle in allocation for g in bundle) == list(range(m))
    own = value(row, allocation[i])
    alpha = 4/(2+3*beta)
    for j, bundle in enumerate(allocation):
        if i == j:
            continue
        weights = [row[g] for g in allocation[i] + bundle]
        attainable = {0}
        for weight in weights:
            attainable |= {x + weight for x in attainable}
        total = sum(weights)
        share = max(min(x, total-x) for x in attainable)
        assert own >= alpha*share, (row, i, allocation, alpha, share)
        assert all(own >= beta*(value(row, bundle)-row[g]) for g in bundle)


def main():
    # Paper example. Goods a through e are represented by 0 through 4.
    rows = [[1, 2, 8, 9, 5], [1, 10, 4, 6, 2], [2, 10, 4, 6, 3]]
    positions = ordered_allocation([sorted(row, reverse=True) for row in rows])
    assert positions == [[0], [1, 4], [2, 3]]
    actual, certificates = epistemic_allocation(rows)
    assert actual == [[3], [1, 0], [2, 4]]
    assert certificates[2] == [[1], [3, 0], [2, 4]]
    check_certificates(rows, actual, certificates, DEFAULT)
    # A singleton agent, an empty inventory and exact nonintegral values.
    for rows in ([[]], [[0, 2, 2]], [[], [], []],
                 [[F(1, 3), 0, F(2, 5)], [F(7, 13), F(1, 2), 0]]):
        actual, certificates = epistemic_allocation(rows)
        check_certificates(rows, actual, certificates, DEFAULT)
    families = 0
    for n, m, alphabet in [(3, 6, 3), (4, 7, 2)]:
        rows = [tuple(reversed(row)) for row in combinations_with_replacement(range(alphabet), m)]
        for profile in combinations_with_replacement(rows, n):
            allocation = ordered_allocation(profile)
            for i, row in enumerate(profile):
                check(row, i, allocation, DEFAULT)
            families += 1
    rng = Random(261206515)
    trials = 0
    for beta in (DEFAULT, F(19, 20), F(1)):
        for _ in range(200):
            n = rng.randint(2, 6)
            m = rng.randint(0, 5*n)
            rows = [[rng.randrange(31) for g in range(m)] for i in range(n)]
            actual, certificates = epistemic_allocation(rows, beta)
            check_certificates(rows, actual, certificates, beta)
            trials += 1
    # A squared, positive comparison establishes the strict algebraic improvement.
    assert F(17, 12)**2 - 2 == F(1, 144)
    # These piecewise affine comparisons need only their breakpoints.
    for r in (F(0), F(23, 75), F(2, 5), F(1)):
        assert min(F(1), F(5, 7)*(1+r)) <= F(4, 5) + r/2
    assert F(3, 2) - F(23, 75) < F(6, 5)
    assert F(333691,334720) < F(997,1000) < F(31873,31874)
    assert F(87151,88293) < F(78,79)
    print(f"Exact algorithm checks: {families} ordered profiles; {trials} general profiles with certificates.")
    print("Certified analytic factors (PMMS, EFX): (5/6, 14/15) and (80/97, 19/20).")
    print("General additive EPMMS: 5/6 > 2*(sqrt(2)-1), since (17/12)^2 - 2 = 1/144.")


if __name__ == '__main__':
    main()
