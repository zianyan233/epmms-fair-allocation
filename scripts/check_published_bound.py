"""Independent arithmetic replay of Feldman–Nissan v1, Theorem 5.2."""
from functools import cmp_to_key
from itertools import product


def sign(x):
    return (x > 0) - (x < 0)


def compare(left, right):
    # Compare p + q*t, t=(sqrt(79)-5)/4.
    p, q = left[0]-right[0], left[1]-right[1]
    a = 4*p - 5*q
    if a*q >= 0:
        return sign(a + q)
    return sign(a)*sign(a*a - 79*q*q)


def versus_t(own, share):
    # A zero MMS imposes no restriction even when testing a strict factor improvement.
    if share == (0, 0):
        return 1
    x, y = own
    p, q = share
    return compare((8*x, 8*y), (27*q, 8*p-20*q))


def main():
    cap = (5, 5, 15)
    shapes = list(product(*(range(c+1) for c in cap)))
    index = {x: i for i, x in enumerate(shapes)}
    parts = [[index[y] for y in product(*(range(c+1) for c in x))] for x in shapes]
    # Mixed-radix indices add and subtract when counts fit coordinatewise.
    v = [[(-3*a+16*b+c, 4*a-16*b) for a,b,c in shapes],
         [(16*a-3*b+c, -16*a+4*b) for a,b,c in shapes]]
    possible = sorted(set(v[0]+v[1]), key=cmp_to_key(compare))
    rank = {x: k for k, x in enumerate(possible)}
    relation = []
    for row in v:
        rv = [rank[x] for x in row]
        shares = [possible[max(min(rv[y], rv[u-y]) for y in splits)]
                  for u, splits in enumerate(parts)]
        relation.append([{y: versus_t(row[y], shares[u]) for y in splits}
                         for u, splits in enumerate(parts)])
    types = [0, 0, 0, 1, 1, 1]
    witness = [index[x] for x in [(1,0,3)]*3 + [(0,2,2)]*2 + [(2,1,2)]]
    assert tuple(map(sum, zip(*(shapes[x] for x in witness)))) == cap
    binding = []
    for i, x in enumerate(witness):
        for j, y in enumerate(witness):
            if i != j:
                result = relation[types[i]][x+y][x]
                assert result >= 0
                if result == 0:
                    binding.append((i+1,j+1))
    levels = [0]*7

    def extend(chosen, remaining):
        i = len(chosen)
        levels[i] += 1
        if i == len(types):
            return
        choices = [remaining] if i+1 == len(types) else parts[remaining]
        for x in choices:
            if i and types[i]==types[i-1] and x<chosen[-1]:
                continue
            if all(relation[types[i]][x+y][x] > 0 and relation[types[j]][x+y][y] > 0
                   for j, y in enumerate(chosen)):
                extend(chosen+[x], remaining-x)

    extend([], index[cap])
    assert levels == [1,576,1601,1727,4246,3008,0]
    assert binding == [(1,6),(2,6),(3,6)]
    print(f"Published six-agent bound: strict survivors by depth {levels}; binding pairs {binding}.")


if __name__ == '__main__':
    main()
