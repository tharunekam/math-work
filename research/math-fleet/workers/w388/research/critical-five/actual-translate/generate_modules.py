"""Generate small kernel proof modules for the exact translated covering interval."""
import hashlib
import json
from pathlib import Path
import sys

def combine(lines, segments, name):
    level = 0
    while len(segments) > 1:
        merged = []
        for i in range(0, len(segments), 2):
            if i+1 == len(segments):
                merged.append(segments[i])
                continue
            start, m, left = segments[i]
            middle, n, right = segments[i+1]
            assert start+m == middle
            label = f"{name}_{level}_{start}"
            lines += [f"private theorem {label} : Interval {CUTOFF} (origin+{start}) {m+n} :=",
                      f"  append (m:={m}) (n:={n}) {left} {right}", ""]
            merged.append((start, m+n, label))
        segments = merged
        level += 1
    return segments[0]

def emit(directory, cert):
    global CUTOFF
    CUTOFF, n = cert["cutoff"], cert["sites"]
    a = int(cert["origin_hex"],16)
    prime = bytearray([1])*(CUTOFF+1)
    prime[:2] = bytes(2)
    for p in range(2,CUTOFF+1):
        if prime[p] and p*p<=CUTOFF:
            prime[p*p::p] = bytes((CUTOFF-p*p)//p+1)
    factors = [0]*n
    for p in range(CUTOFF,1,-1):
        if prime[p] and p%5 in (2,3):
            for j in range((-a)%p,n,p):
                factors[j]=p
    packed = b"".join(p.to_bytes(4,"little") for p in factors)
    assert hashlib.sha256(packed).hexdigest() == cert["witness_le32_sha256"]
    assert all(p>1 and (a+j)%p==0 for j,p in enumerate(factors))
    directory.mkdir(parents=True,exist_ok=True)
    (directory/"W388Origin.lean").write_text("import TranslatedCover\n\nnamespace W388Actual\n\ndef origin : Nat := "+hex(a)+"\n\nend W388Actual\n")
    all_parts = []
    modules = []
    for start in range(0,n,1024):
        length = min(n-start,1024)
        module = f"W388Part{start//1024:03d}"
        lines = ["import W388Origin","","namespace W388Actual","open W388TranslatedCover",
                 "set_option maxRecDepth 10000",""]
        pieces = []
        for j in range(start,start+length,128):
            w = factors[j:min(start+length,j+128)]
            lines += [f"private def witness_{j} : List Nat := ["+",".join(map(str,w))+"]",
                      f"private theorem checked_{j} : Interval {CUTOFF} (origin+{j}) {len(w)} :=",
                      f"  sound {CUTOFF} (origin+{j}) witness_{j} (by rfl)",""]
            pieces.append((j,len(w),f"checked_{j}"))
        j,k,proof = combine(lines,pieces,f"internal_{start}")
        assert (j,k)==(start,length)
        label = f"part_{start}"
        lines += [f"theorem {label} : Interval {CUTOFF} (origin+{start}) {length} := {proof}",
                  f"#print axioms {label}","end W388Actual",""]
        (directory/(module+".lean")).write_text("\n".join(lines))
        all_parts.append((start,length,label))
        modules.append(module)
    lines = ["import "+m for m in modules]+["","namespace W388Actual","open W388TranslatedCover",""]
    lo, total, proof = combine(lines,all_parts,"joined")
    assert (lo,total)==(0,n)
    lines += [f"theorem translated_cover : ∀ j < {n}, Hit {CUTOFF} (origin+j) := {proof}",
              "#print axioms translated_cover","end W388Actual",""]
    (directory/"W388Translated41999.lean").write_text("\n".join(lines))
    return ["TranslatedCover","W388Origin",*modules,"W388Translated41999"]

if __name__=="__main__":
    out=Path(sys.argv[2])
    names=emit(out,json.loads(Path(sys.argv[1]).read_text()))
    (out/"order.json").write_text(json.dumps(names)+"\n")
