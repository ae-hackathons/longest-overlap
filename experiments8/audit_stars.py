"""Exhaust the local mixed-cycle cases and independently reconstruct the table.

Run with Python 3.10+ and no third-party modules. The geometry linking this
finite check to the abstract Lean statement is explained in SHARED-CYCLES.md.
"""

if not __debug__:
    raise RuntimeError("The checker requires assertions. Remove -O or PYTHONOPTIMIZE.")

from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
import re

root = Path(__file__).resolve().parents[1] / "LengthEight"
text = (root / "StarTable.lean").read_text()
parts = re.findall(r"^def batch(\d+) : List Entry := \[(.+)\]$", text, re.M)
assert [int(i) for i, _ in parts] == list(range(93))
assert (
    "def table : List (List Entry) := ["
    + ",".join("batch" + i for i, _ in parts)
    + "\n]"
    in text
)
rows = []
for _, part in parts:
    matches = re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", part)
    assert ",".join("⟨" + ",".join(row) + "⟩" for row in matches) == part
    rows.extend(tuple(map(int, row)) for row in matches)
potential = {}
caps = {}
for code, a, b, limit in rows:
    assert code not in caps and 9 * limit + a <= 920 + b
    assert potential.setdefault(code // 10, a) == a
    assert potential.setdefault(code % 10000000, b) == b
    caps[code] = limit
assert len(rows) == 7432


def label(block):
    """Return all possible endpoint phases under the required periodicities.
    A forced repeated edge rules out this block even under further equalities.
    Host-to-host repeats are deliberately allowed, enlarging the search.
    """
    # index 0 is the letter just before the first seven-letter vertex
    parent = list(range(len(block) + 8))

    def find(u):
        while parent[u] != u:
            u = parent[u]
        return u

    active = [(i + 1, q) for i, S in enumerate(block) for q in S]
    for i, q in active:
        for t in range(7 - q):
            parent[find(i + t)] = find(i + t + q)
    H = bytes(find(i) for i in range(len(parent)))
    used = set(H[j : j + 8] for j in range(len(block) + 1))
    words = []
    for i, q in active:
        W = H[i : i + q] * 9
        for j in range(q):
            t = W[j : j + 8]
            if t in used:
                return None
            used.add(t)
        words.append(tuple(W[j : j + 7] for j in range(q)))
    return sorted(words, key=len)


@lru_cache(maxsize=100000)
def overlap(a, b):
    for t in range(7, 0, -1):
        if a.endswith(b[:t]):
            return t
    return 0


tally = Counter()


def certify(V, demand):
    """Check the cap for every rotation, using a matching lower bound.
    mask_best[m] is the maximum matching weight on the chosen vertices in m.
    Once a matching meets demand, it works for every extension of this prefix.
    """

    # a disjoint matching of overlap constraints is a lower bound on total cost
    def search(chosen, mask_best):
        if len(chosen) == len(V):
            raise AssertionError((chosen, demand))
        for a in V[len(chosen)]:
            old = len(mask_best)
            new = [0] * old
            for mask, prev in enumerate(mask_best):
                val = prev
                for j, b in enumerate(chosen):
                    if mask >> j & 1:
                        val = max(
                            val,
                            mask_best[mask ^ (1 << j)] + overlap(a, b) + overlap(b, a),
                        )
                if val >= demand:
                    break
                new[mask] = val
            else:
                search(chosen + [a], mask_best + new)
            tally["branches checked"] += 1

    search([], [0])


# Separate reconstruction of the supplied caps. The direct check above uses
# all attachments. The generator uses the best single pair of base cycles
# or a matching consisting of the pairs located at the same site.
@lru_cache(maxsize=None)
def pair_minimum(base):
    phases = label(base)

    def visit(i, chosen, high, best):
        if i == len(phases):
            return min(best, high)
        for a in phases[i]:
            value = max([high] + [overlap(a, b) + overlap(b, a) for b in chosen])
            if value < best:
                best = visit(i + 1, chosen + [a], value, best)
        return best

    return visit(0, [], 0, 15)


reconstructed = {}
subsets = [
    S for n in range(7) for S in combinations(range(1, 7), n) if label([S]) is not None
]
print("site choices", subsets, flush=True)


def explore(block, code):
    for S in subsets:
        B = block + [S]
        V = label(B)
        if V is None:
            continue
        u = 10 * code + (min(S) if S else 0)
        if len(B) < 8:
            explore(B, u)
            continue
        tally["decorated blocks"] += 1
        raw = sum(84 - 13 * len(w) for w in V)
        base = tuple(s[:1] for s in B)
        pairs = sum(14 - sum(s) for s in B if len(s) == 2)
        cap = raw - 6 * max(pairs, pair_minimum(base))
        reconstructed[u] = max(cap, reconstructed.get(u, 0))
        extra = raw - caps[u]
        if extra > 0:
            tally["positive demands"] += 1
            try:
                certify(V, (extra + 5) // 6)
            except AssertionError:
                print(B, u, extra, V)
                raise


explore([], 0)
print("potentials", len(potential), "rows", len(rows), dict(tally))

assert reconstructed == caps
# Maximal path weights with zero initial potentials. Reproduce all four
# columns, including consistent potentials for the seven-digit states.
D = {v: 0 for v in potential}
for _ in range(len(D) + 1):
    changed = False
    for code, cap in sorted(reconstructed.items()):
        u, v = code // 10, code % 10000000
        value = D[u] + 9 * cap - 920
        if D[v] < value:
            D[v] = value
            changed = True
    if not changed:
        break
assert not changed and D == potential
assert rows == [
    (x, D[x // 10], D[x % 10000000], cap) for x, cap in sorted(reconstructed.items())
]
print("All table rows reconstructed and checked.")
