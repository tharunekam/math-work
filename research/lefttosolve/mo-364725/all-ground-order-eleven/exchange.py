"""Verify signed one-column exchanges on every possible ground for labeled exceptional squares."""
import argparse
import json
from pathlib import Path


def determinant(a):
    a = [row[:] for row in a]
    n = len(a)
    previous = sign = 1
    for j in range(n-1):
        i = next((i for i in range(j,n) if a[i][j]),None)
        if i is None:
            return 0
        if i != j:
            a[i],a[j] = a[j],a[i]
            sign = -sign
        pivot = a[j][j]
        for u in range(j+1,n):
            for v in range(j+1,n):
                value,remainder = divmod(a[u][v]*pivot - a[u][j]*a[j][v],previous)
                assert not remainder
                a[u][v] = value
        previous = pivot
    return sign*a[-1][-1] if n else 1


def boundary(rows, top):
    out = []
    for row in rows:
        extra = top ^ row
        if row & top != row or extra.bit_count()!=1:
            out.append(0)
        else:
            out.append((-1)**((row & (extra-1)).bit_count()))
    return out


def verify(d, rows, columns):
    n = len(rows)
    assert n==len(columns)==len(set(rows))==len(set(columns))
    assert len({r.bit_count() for r in rows})==1
    assert all(c.bit_count()==rows[0].bit_count()+1 for c in columns)
    a = [list(row) for row in zip(*(boundary(rows,col) for col in columns))]
    signed = determinant(a)
    assert abs(signed)==d
    # Transpose of the cofactor matrix. Row j lists all replacements for column j.
    adj = [[(-1)**(i+j)*determinant([row[:j]+row[j+1:] for h,row in enumerate(a) if h!=i])
            for i in range(n)] for j in range(n)]
    assert all(sum(adj[i][k]*a[k][j] for k in range(n))==signed*(i==j) for i in range(n) for j in range(n))
    tops = sorted({x|y for i,x in enumerate(rows) for y in rows[:i] if (x^y).bit_count()==2})
    candidates = [(f"coface-{t}",boundary(rows,t)) for t in tops]
    # A coface with exactly one nonzero row has vector ±e_i. All its possible outcomes are covered.
    candidates.extend((f"singleton-{i}",[int(i==j) for j in range(n)]) for i in range(n))
    tests = []
    for label,v in candidates:
        determinants=[sum(b*x for b,x in zip(row,v)) for row in adj]
        if all(x % d == 0 for x in determinants):
            continue
        unit = next((i for i,x in enumerate(determinants) if abs(x)==1), None)
        tests.append({"candidate":label,"replacement_index":unit,"signed_determinants":determinants})
    return {"rows":rows,"columns":columns,"signed_determinant":signed,
            "all_possible_multientry_cofaces":len(tops),"singleton_gauges":n,
            "outside_columns":len(tests),"unit_replacements":sum(t["replacement_index"] is not None for t in tests),
            "tests":tests}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("receipts",nargs="+",type=Path)
    args=parser.parse_args()
    configurations={}
    for path in args.receipts:
        r=json.loads(path.read_text())
        assert r["generator_exit"]==r["auditor_exit"]==0
        for line in r["auditor_stdout"].splitlines():
            if not line.startswith("exception "):
                continue
            words=line.split()
            s=words.index("columns")
            rows=tuple(sorted(map(int,words[3:s])))
            cols=tuple(sorted(map(int,words[s+1:])))
            configurations[rows,cols]=int(words[1])
    print(json.dumps([verify(d,list(rs),list(cs)) for (rs,cs),d in sorted(configurations.items())],indent=2))


if __name__=="__main__":
    main()
