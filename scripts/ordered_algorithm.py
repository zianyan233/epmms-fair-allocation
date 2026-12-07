"""Ordered PMMS and general EPMMS via observer-dependent envy thresholds."""
from fractions import Fraction as F

DEFAULT = F(14, 15)


def value(row, bundle):
    return sum(row[g] for g in bundle)


def initialize(rows):
    """Feldman–Nissan Lemma 4.1. Input includes at least 2n+1 ranked goods."""
    n = len(rows)
    for k in range(n):
        pairs = [[k + j, 2*n - k - 1 - j] for j in range(n-k)]
        eligible = [i for i, row in enumerate(rows)
                    if all(value(row, pair) >= row[k] for pair in pairs)]
        if len(eligible) >= n-k:
            break
    singleton_owners = [i for i in range(n) if i not in eligible]
    for i in eligible:
        if len(singleton_owners) == k:
            break
        if rows[i][k-1] >= 2*rows[i][2*n-k]:
            singleton_owners.append(i)
    assert len(singleton_owners) == k
    bundles = [[] for _ in rows]
    for g, i in enumerate(singleton_owners):
        bundles[i] = [g]
    for i, pair in zip((i for i in range(n) if i not in singleton_owners), pairs):
        bundles[i] = pair
    return bundles, 2*n-k


def envy_threshold(row, bundle, baseline):
    total = value(row, bundle)
    least = min((row[g] for g in bundle), default=0)
    return max(baseline*total, min(total, F(5, 7)*(total+least)))


def directed_cycle(edges):
    """Return the vertices of one directed cycle in successor order."""
    finished = set()
    for start in range(len(edges)):
        if start in finished:
            continue
        path = [start]
        position = {start: 0}
        stack = [iter(edges[start])]
        while stack:
            j = next(stack[-1], None)
            if j is None:
                stack.pop()
                node = path.pop()
                del position[node]
                finished.add(node)
            elif j in position:
                return path[position[j]:]
            elif j not in finished:
                position[j] = len(path)
                path.append(j)
                stack.append(iter(edges[j]))
    return []


def ordered_allocation(rows, baseline=DEFAULT):
    """Rows must be in the common weakly decreasing order; tie-break by index."""
    assert rows and DEFAULT <= baseline <= 1
    n, m = len(rows), len(rows[0])
    assert all(len(row) == m and all(x >= 0 for x in row)
               and all(a >= b for a, b in zip(row, row[1:])) for row in rows)
    if n == 1:
        return [list(range(m))]
    valuations = [list(row) + [0]*max(0, 2*n+1-m) for row in rows]
    bundles, first = initialize(valuations)
    for g in range(first, len(valuations[0])):
        while True:
            edges = []
            for i, row in enumerate(valuations):
                own = value(row, bundles[i])
                edges.append([j for j, bundle in enumerate(bundles)
                              if own < envy_threshold(row, bundle, baseline)])
            cycle = directed_cycle(edges)
            if not cycle:
                break
            successors = cycle[1:] + cycle[:1]
            replacements = [bundles[j] for j in successors]
            for i, bundle in zip(cycle, replacements):
                bundles[i] = bundle
        targets = {j for outgoing in edges for j in outgoing}
        source = next(i for i in range(n) if i not in targets)
        bundles[source].append(g)
    return [[g for g in bundle if g < m] for bundle in bundles]


def epistemic_allocation(rows, baseline=DEFAULT):
    """Return the allocation and one explicit epistemic certificate per agent."""
    m = len(rows[0])
    ordered = [sorted(row, reverse=True) for row in rows]
    positions = ordered_allocation(ordered, baseline)
    owner = {p: i for i, bundle in enumerate(positions) for p in bundle}
    remaining = set(range(m))
    actual = [[] for _ in rows]
    for p in range(m):
        i = owner[p]
        g = max(remaining, key=lambda h: (rows[i][h], -h))
        remaining.remove(g)
        actual[i].append(g)
    certificates = []
    for i, row in enumerate(rows):
        other_goods = sorted(set(range(m)).difference(actual[i]), key=lambda h: (-row[h], h))
        other_positions = [p for p in range(m) if owner[p] != i]
        replacement = dict(zip(other_positions, other_goods))
        certificates.append([actual[i][:] if j == i else [replacement[p] for p in bundle]
                             for j, bundle in enumerate(positions)])
    return actual, certificates
