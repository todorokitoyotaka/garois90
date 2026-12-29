# 巡回群の最小例と観測強度の再現

[調査レポートに戻る](REVIEW.md)　Python 3.9 以降の標準ライブラリを使う。各コードは独立して動く。以下の各節はそのまま実行したコードである。

<a id="enumerate"></a>

## 1. 最小次元の探索

自明指標は自己共役なので初めから除く。重複ありで全列挙し、忠実性、逆指標を含まないこと、各極大部分群への制限で共役対が揃うことを順に調べる。出力のキーは（複素次元、異なる指数の個数、S の小数第 6 位までの値）、値は解の個数である。最小次元の判定は整数のみで行い、S の比較に浮動小数点を使う。

```python
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd, pi, sin

def scan(N, limit):
    primes = [p for p in range(2, N+1) if N % p == 0
              and all(p % i for i in range(2, p))]
    for n in range(1, limit+1):
        for X in combinations_with_replacement(range(1,N), n):
            if gcd(N,*X) != 1 or any(-x % N in X for x in X):
                continue
            if all(sorted(x % (N//p) for x in X) ==
                   sorted(-x % (N//p) for x in X) for p in primes):
                strength = min(abs(sum(sin(2*pi*x*t/N) for x in X))/n
                               for t in range(1,N) if gcd(t,N) == 1)
                yield X, round(strength, 6)

for N, limit in [(6,2),(12,4),(15,3),(20,4),(30,6),(60,4)]:
    examples = list(scan(N,limit))
    print(N,Counter((len(X),len(set(X)),s) for X,s in examples))
    if N == 20:
        print(examples)
```

<a id="sine"></a>

## 2. 正弦積と整数積

r と −r および t と −t を同一視する。正弦積については最大値からの差が 10⁻¹² 未満のものを同点とする。両方を最大化する r の存在を比較するため、最大化集合の共通部分が空かどうかを調べる。

```python
from math import pi, sin

def compare(p):
    d = [min(x, p-x) for x in range(p)]
    w = [sin(pi*x/p) for x in d]
    result = {}
    for r in range(1, (p+1)//2):
        idx = [(t, r*t % p) for t in range(1, (p+1)//2)]
        result[r] = (min(w[t]*w[y] for t,y in idx),
                     min(t*d[y] for t,y in idx))
    best = max(v[0] for v in result.values())
    top = max(v[1] for v in result.values())
    good = [r for r,(s,z) in result.items() if abs(s-best)<1e-12]
    return good,best,top,[r for r,(s,z) in result.items() if z==top]
diff=[]
primes=[p for p in range(3,200,2) if all(p%j for j in range(2,p))]
for p in primes:
    a,s,b,c=compare(p)
    if not set(a)&set(c): diff.append(p)
    if p<20 or p in [29,59,101,199] or p in diff[:2]:
        print(p,a,round(s,7),b,c)
print(len(primes),diff)
```

## 3. 順位の異なる二例を再計算

十進 70 桁の作業精度で Machin の公式と正弦の級数を用いた。各素数について、正弦積上位 4 件と整数積最大の候補を出力する。末尾二列は正弦積を最小にした距離の組。数値の再確認であり、区間演算による誤差保証は行っていない。

```python
from decimal import Decimal as D, getcontext
getcontext().prec = 70
def arctan_inv(n):
    term = D(1)/n
    val = term
    for k in range(1, 64):
        term *= -D(1)/(n*n)
        val += term/(2*k+1)
    return val
pi = 16*arctan_inv(5) - 4*arctan_inv(239)
def sine(x):
    term = val = x
    for k in range(1, 40):
        term *= -x*x/((2*k)*(2*k+1))
        val += term
    return val
for p in (97,163):
    d = [min(x,p-x) for x in range(p)]
    w = [sine(pi*a/p) for a in d]
    rows = []
    for r in range(1, (p+1)//2):
        pairs = [(t, d[r*t%p]) for t in range(1, (p+1)//2)]
        s,a,b = min((w[x]*w[y],x,y) for x,y in pairs)
        z = min(x*y for x,y in pairs)
        rows.append((r, z, s, a, b))
    zmax=max(z for r,z,s,a,b in rows)
    for r,z,s,a,b in sorted(rows,key=lambda row:-row[2])[:4]+[x for x in rows if x[1]==zmax]:
        print(p,r,z,round(s,12),a,b)
```
