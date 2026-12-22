"""Exploratory search, independent of the Lean proof.

Normalize a 7-letter contact at position zero on a host of length 8 to 12.
Try one or two side cycles under the placement bounds in gen. Keep the
minimal letter identifications forced by those contacts. Delete one to
three input edges so that every retained edge uses a private letter.
Test an internal merge schedule repeated identically across fresh copies.
Counts include equivalent templates. A negative search cannot exclude
other placements, identifications, input sets or cross-copy schedules.
"""

from deeper import A, compatible, mark
from itertools import product, combinations
from itertools import permutations
from collections import defaultdict, Counter
from functools import lru_cache
import sys


def template(p, pattern):
    h = list(range(p))
    for i, q in pattern:
        for j in range(7 - q):
            x, y = h[(i + j) % p], h[(i + j + q) % p]
            h = [x if z == y else z for z in h]
    h = "".join(chr(65 + i) for i in h)
    W = [h] + [(h * 2)[i : i + q] for i, q in pattern]
    if compatible(W, 8):
        return W


def gen(p, rel=True):
    # mark the parent contact at site 0
    P = [
        (i, q)
        for q in range(1, 7)
        for i in range(p)
        if not rel or (8 - q <= i <= p - 8 + q and i != 0)
    ]

    def rec(i, z):
        for j in range(i, len(P)):
            t = (*z, P[j])
            W = template(p, t)
            if W:
                yield W, t
                if len(t) < 2:
                    yield from rec(j + 1, t)

    yield from rec(0, ())


@lru_cache(200000)
def reach(Q, budget, hub):
    # Try the best internal overlap only when no larger cross-copy match exists.
    mx = max(
        (A(s, w) for i, (_, s) in enumerate(Q) for j, (w, _) in enumerate(Q) if i != j),
        default=0,
    )
    if mx > budget or any(A(s, mark(w, hub)) > mx for _, s in Q for w, _ in Q):
        return False
    if mx == 0:
        return True
    return any(
        reach(
            tuple(
                sorted([pair for k, pair in enumerate(Q) if k not in (i, j)] + [(u, z)])
            ),
            budget - mx,
            hub,
        )
        for i, (u, s) in enumerate(Q)
        for j, (w, z) in enumerate(Q)
        if i != j and A(s, w) == mx
    )


def connect(v, w):
    if len(v) > len(w):
        for a in permutations(v, len(w)):
            yield list(zip(a, w))
    else:
        for a in permutations(w, len(v)):
            yield list(zip(v, a))


def residual(edges, period, hub):
    In, Out = defaultdict(list), defaultdict(list)
    for i, e in enumerate(edges):
        In[e[1:]].append(i)
        Out[e[:-1]].append(i)
    # Match incoming to outgoing edges and cut each remaining circuit.
    for M in product(*(connect(In[v], Out[v]) for v in In.keys() & Out.keys())):
        s = dict(z for a in M for z in a)
        left = set(range(len(edges)))
        Q = []
        C = []
        for i in left - set(s.values()):
            j = i
            while j in s:
                left.remove(j)
                j = s[j]
            left.remove(j)
            Q.append((edges[i][:-1], edges[j][1:]))
        while left:
            j = min(left)
            opts = []
            while j in left:
                t = edges[j][:7]
                if len(In[t]) == len(Out[t]):
                    opts.append(t)
                left.remove(j)
                j = s[j]
            C.append(opts)
        # Strict inequality against the cost of the full repeating block.
        limit = len(edges) + 7 * (len(Q) + len(C)) - 1 - 25 * period // 12
        if limit < 0:
            continue
        if any(
            A(v, w) > min(limit, 6)
            for i, (_, v) in enumerate(Q)
            for j, (w, _) in enumerate(Q)
            if i != j
        ):
            continue
        for R in product(*C):
            if len(set(R)) != len(R):
                continue
            if any(A(t, mark(t, hub)) > limit for t in R):
                continue
            if any(A(v, w) > min(limit, 6) for v in R for w in R if v != w):
                continue
            T = tuple(sorted(Q + [(t, t) for t in R]))
            if reach(T, limit, hub):
                return T, limit


def explore(p, holes):
    totals = Counter()
    for W, P in gen(p):

        hub = W[0][:7]
        edges = [(w * 9)[j : j + 8] for w in W for j in range(len(w))]
        must = [j for j, e in enumerate(edges) if set(e) <= set(hub)]
        if len(must) > holes:
            continue
        for M in combinations(
            [j for j in range(len(edges)) if j not in must], holes - len(must)
        ):
            B = [e for j, e in enumerate(edges) if j not in M and j not in must]
            totals[len(W)] += 1
            Z = residual(B, len(edges), hub)
            if Z:
                print("CANDIDATE", W, M, must, Z, flush=True)
                return True
    print("trials", p, holes, totals, reach.cache_info(), flush=True)


if __name__ == "__main__":
    for holes in (1, 2, 3):
        for p in range(8, 13):
            if explore(p, holes):
                sys.exit(1)
