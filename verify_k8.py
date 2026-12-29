"""Exhaustive check of case (0,3,0) in EXACT.md section 7 (standard library only).

Four core labels and k coordinates. A coordinate is good if it merges two core
labels, or if outside labels form pairs with at least two core labels in it.
How many outside labels are needed to make all k coordinates good? Only the
partition of the core induced by each coordinate matters. Labels are taken to be
determined by these coordinates (squarefree N); the proof in the text is general."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

import itertools


def partitions(n):
    out = [(0,)]
    for _ in range(n-1):
        out = [p+(x,) for p in out for x in range(max(p)+2)]
    return out


def needed(core_columns):
    """Least number of outside labels, by exhaustion over shared ones."""
    k = len(core_columns)
    V = [tuple(col[c] for col in core_columns) for c in range(4)]
    if len(set(V)) < 4:
        return None
    dist = {(a, b): [q for q in range(k) if V[a][q] != V[b][q]]
            for a, b in itertools.combinations(range(4), 2)}
    merged = {d[0] for d in dist.values() if len(d) == 1}
    open_ = [q for q in range(k) if q not in merged]
    # An outside label paired with two core labels a, b in different open
    # coordinates is a common neighbour, so a and b differ in exactly two.
    shared = {}
    for (a, b), d in dist.items():
        if len(d) == 2:
            for q in d:
                x = V[a][:q]+(V[b][q],)+V[a][q+1:]
                if x not in V:
                    shared[x] = frozenset((r, c) for c in range(4) for r in open_
                                          if [i for i in range(k) if x[i] != V[c][i]] == [r])
    pool = [s for s in shared.values() if len(s) > 1]
    best = 2*len(open_)
    for m in range(1, len(pool)+1):
        for pick in itertools.combinations(pool, m):
            have = set().union(*pick)
            missing = sum(max(0, 2-len({c for r, c in have if r == q})) for q in open_)
            best = min(best, m+missing)
    return best


def least(k):
    """Minimum over all cores. Constant coordinates cost exactly 2 each, so
    only the multiset of non-constant ones is enumerated."""
    varying = [p for p in partitions(4) if max(p)]
    best, count = None, 0
    for m in range(2, k+1):
        for cols in itertools.combinations_with_replacement(varying, m):
            count += 1
            n = needed_fast(cols)
            if n is not None and (best is None or n+2*(k-m) < best):
                best = n+2*(k-m)
    return best, count


def needed_fast(cols):
    V = [tuple(col[c] for col in cols) for c in range(4)]
    if len(set(V)) < 4:
        return None
    d = [sum(x != y for x, y in zip(V[a], V[b])) for a, b in itertools.combinations(range(4), 2)]
    if 2 not in d:                           # nothing can be shared
        merged = {next(q for q in range(len(cols)) if V[a][q] != V[b][q])
                  for (a, b), n in zip(itertools.combinations(range(4), 2), d) if n == 1}
        return 2*(len(cols)-len(merged))
    return needed(cols)


if __name__ == "__main__":
    for k, outside in ((7, 6), (8, 8)):
        best, count = least(k)
        print(f"k={k}: {count} cores, at least {best} outside labels needed, {outside} available")
        assert best > outside
