"""Replay the literal Lean row ledger against its signed integer witness tables."""
import gzip
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WITNESS = ROOT.parent / "prefix-energy-refinement/certificate53.json.gz"
LEDGER = ROOT / "Certificate53Records.lean"


def n(token):
    return int(token.strip("()"),0)


def parsed_records(source):
    pattern = re.compile(r"  \((\..+), (\(?-?\d+\)?)\)\]?,?")
    for line in source.splitlines():
        if "  (." not in line:
            continue
        tag, mult = pattern.fullmatch(line).groups()
        fields = tag.split()
        op, args = fields[0][1:], fields[1:]
        if op == "five":
            args = [[n(x) for x in args[0].strip("[]").split(",")]]
        else:
            args = [a[1:] if a.startswith(".") else n(a) for a in args]
        yield op, args, n(mult)


def admissible(s,j):
    return (j <= s+1 and j <= 657-s and (s>328 or j>0) and
            (s%2==0 or j%2==0) and (s!=0 or j==1) and
            (s!=1 or j==2) and (s!=2 or j%2==1))


def check_snapshot(path, residual, rhs):
    """Reconstruct all 8,192 coefficients in the emitted Lean prefix state."""
    literal=path.read_text()
    encoded=re.findall(r"\(Tree.zero 5\)|\(page 112 5 (0x[0-9a-f]+)\)",literal)
    assert len(encoded)==256
    leaves=[]
    for digits in encoded:
        word=int(digits,16) if digits else 0
        for _ in range(32):
            z=word%2**112
            leaves.append(z//2 if z%2==0 else -(z//2)-1)
            word//=2**112
        assert word==0
    for i,v in enumerate(residual):
        assert leaves[int(f"{i:013b}"[::-1],2)]==v
    scalar=re.search(r", (\(?-?\d+\)?)⟩\nend",literal)
    assert scalar and n(scalar[1])==rhs


def main():
    raw = WITNESS.read_bytes()
    witness = json.loads(gzip.decompress(raw))
    literal = LEDGER.read_bytes()
    rows = list(parsed_records(literal.decode()))
    assert len(rows)==1517 and len(witness["dual"])==1517
    numeric = sorted(witness["tables"])
    slots = [[j for j in range(8) if admissible(s,j)] for s in range(657)]
    z = lambda s,j:329+8*s+j
    d = lambda h:5585+h
    e = lambda h:5914+h
    q = 10**26
    residual = [0]*8192
    for s,js in enumerate(slots):
        for j in js:
            residual[z(s,j)]=-q*j*j
    for h in range(1,329):
        residual[e(h)]=2*q
    snapshots={}
    if len(sys.argv)>1:
        directory=Path(sys.argv[1])
        bounds=json.loads((directory/"boundaries.json").read_text())
        next_index=0
        for k,(start,length) in enumerate(bounds,1):
            assert start==next_index and length>0
            next_index+=length
            snapshots[next_index]=directory/f"DualSnapshot{k:02d}.lean"
        assert next_index==len(rows)
        check_snapshot(directory/"DualSnapshot00.lean",residual,0)
    def site(s, fn):
        return [(z(s,j),fn(j)) for j in slots[s]]
    def sums(fn):
        return [(z(s,j),j*fn(s)) for s in range(657) for j in slots[s]]
    def mem(fn):
        return [(a,fn(a)) for a in range(329)]
    def dif(fn):
        return [(d(h),fn(h)) for h in range(1,329)]
    five=witness["five"]
    spectra=[]
    for key in numeric:
        A,C,V=witness["tables"][key]
        slack=max(0,max(2*A[a]*A[b]-C[a+b]-V[a-b] for a in range(329) for b in range(a+1)))
        spectra.append((A,C,V,slack))
    counts=Counter()
    groups=[]
    rhs_total=0
    atom_count=0
    for i,(op,args,m) in enumerate(rows):
        counts[op]+=1
        if op not in {"card","one","parity","mass","dmass","odd","m1","m2"}:
            assert m<=0
        rhs=0
        if op=="card": terms=mem(lambda a:1); rhs=53
        elif op=="one": terms=site(args[0],lambda j:1); rhs=1
        elif op=="parity":
            s,=args; assert s%2==0
            terms=site(s,lambda j:j%2)+[(s//2,-1)]
        elif op=="mass": terms=sums(lambda s:1); rhs=2809
        elif op=="dmass": terms=dif(lambda h:1); rhs=1378
        elif op=="odd": terms=sums(lambda s:s%2)+dif(lambda h:-2*(h%2))
        elif op=="m1": terms=sums(lambda s:s)+mem(lambda a:-106*a)
        elif op=="m2": terms=sums(lambda s:s*s)+dif(lambda h:2*h*h)+mem(lambda a:-212*a*a)
        elif op=="quad":
            h,j=args; terms=[(d(h),2*j+1),(e(h),-1)]; rhs=j*(j+1)
        elif op in {"fixed","pair"}:
            axis,k=args[:2]
            if axis=="sum": offsets=[(a,k-a,1 if 2*a==k else 2) for a in range(max(0,k-328),k//2+1)]
            else: offsets=[(a,a+k,1) for a in range(329-k)]
            terms=[]
            sign=-1
            for index,(a,b,u) in enumerate(offsets):
                if op=="fixed":
                    if a<2 and b<2: rhs-=u
                    elif a<2: terms.append((b,u))
                    elif b<2: terms.append((a,u))
                elif args[2]=="upper":
                    sign=1
                    terms.append((a if args[3]>>index&1 else b,-u))
                elif a==b: terms.append((a,u))
                elif args[3]>>index&1: terms.extend(((a,u),(b,u))); rhs+=u
            if op=="pair" and args[2]=="upper": sign=1
            terms+=site(k,lambda j:sign*j) if axis=="sum" else [(d(k),sign)]
        elif op=="five":
            c,=args
            terms=sums(lambda s:five["L"][s])+dif(lambda h:-2*five["W"][h])
            terms+=mem(lambda a:2*sum(u*v for u,v in zip(c,five["F"][a])))
            rhs=five["W"][0]*53-(10474637-5926)*2809+sum(v*v for v in c)
        elif op=="spectrum":
            key,y=args
            A,C,V,slack=spectra[key]
            terms=sums(lambda s:-C[s])+dif(lambda h:-2*V[h])+mem(lambda a:4*y*A[a])
            rhs=V[0]*53+2*y*y+slack*2809
        else:
            raise ValueError(op)
        orig,original_weight=witness["dual"][i]
        origin_args=orig[1:]
        if orig[0]=="spectrum": origin_args=[numeric.index(origin_args[0]),origin_args[1]]
        if orig[0] in ("fixedsum","fixeddiff"): origin_args=[orig[0][5:],*origin_args]
        if orig[0]=="pair": origin_args=origin_args[:3]+[int(origin_args[3],16)]
        assert m==original_weight and args==origin_args and (op==orig[0] or op=="fixed")
        for code,c in terms: residual[code]-=m*c
        atom_count+=len(terms)
        rhs_total+=m*rhs
        if i+1 in snapshots: check_snapshot(snapshots[i+1],residual,rhs_total)
        if i%32==31 or i==len(rows)-1:
            digest=hashlib.sha256("\n".join(map(str,residual)).encode()).hexdigest()
            groups.append({"processed":i+1,"rhs":rhs_total,"coefficient_sha256":digest})
    def upper(i):
        if i<5585: return 1
        if i<5914: return min(53,329-(i-5585))
        if i<6243: return min(53,329-(i-5914))**2
        return 0
    box=sum(min(c*int(i<2),c*upper(i)) for i,c in enumerate(residual))
    expected=json.loads((WITNESS.parent/"audit53.json").read_text())
    assert (rhs_total,box)==(expected["rhs_part"],expected["box_part"])
    report={"witness_sha256":hashlib.sha256(raw).hexdigest(),
            "lean_records_sha256":hashlib.sha256(literal).hexdigest(),
            "lean_decoder_sha256":hashlib.sha256((ROOT/"Decode53.lean").read_bytes()).hexdigest(),
            "integer_columns":8192,"valid_variables":329+sum(map(len,slots))+2*328,
            "nonzero_residuals":sum(c!=0 for c in residual),"records":len(rows),
            "row_atoms_including_zero_coefficients":atom_count,"row_families":dict(counts),
            "rhs":rhs_total,"box_min":box,"lower":rhs_total+box,"scaled_objective":-q*2809,
            "strict_gap":rhs_total+box+q*2809,"groups":groups}
    if snapshots:
        report["packed_snapshots_checked"]=len(snapshots)+1
        report["packed_residual_word_comparisons"]=(len(snapshots)+1)*8192
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
