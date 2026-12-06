"""Independently reconstruct the catalogued native carrier-pair incompatibilities with raw physical points."""
import argparse
import hashlib
import json
from itertools import product
from pathlib import Path

def check(ok, why):
    if not ok:
        raise ValueError(why)

def plus(a,b,sign=1):
    out,place=0,1
    for _ in range(7):
        out+=place*((a%3+sign*(b%3))%3)
        a,b,place=a//3,b//3,3*place
    return out

def projective(a):
    return min(a,plus(0,a,-1))

def orbit(d,t):
    return {d,projective(plus(d,t)),projective(plus(d,t,-1))}

def literal(d,t):
    return min(orbit(d,t))*2187+t

def check_growth(original, cells, seed, steps, terminal):
    m=original.copy()
    for key in cells:
        d,t=divmod(key,2187)
        check(literal(d,t)==key,"noncanonical signed cell")
        for v in orbit(d,t):
            check(m.get(v,t)==t,"incompatible signed premise")
            m[v]=t
    pts=set(seed)
    check(len(pts)==3,"initial triple")
    for x,y,d,t,z in steps:
        check(x in pts and y in pts and x!=y and z not in pts,"invalid physical growth")
        check(projective(plus(x,y,-1))==d and m.get(d)==t,"signed line not derivable")
        check(plus(t,plus(x,y),-1)==z,"incorrect physical third point")
        pts.add(z)
    check(len(steps)==25 and len(pts)==28 and pts==set(terminal),"wrong terminal")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ["roster","forest","pencil_dir","certificate"]:
        p.add_argument(name,type=Path)
    a=p.parse_args()
    cert=json.loads(a.certificate.read_text())
    raw=a.roster.read_bytes()
    check(hashlib.sha256(raw).hexdigest()==cert["input_digest"],"wrong roster")
    lines=iter(raw.splitlines())
    check(int(next(lines))==109,"109 original signed labels")
    original=dict(tuple(map(int,next(lines).split())) for _ in range(109))
    originals=list(original)[1:]
    native=[]
    for i in range(36):
        axes=originals[3*i:3*i+3]
        check(len({original[d] for d in axes})==1,"old orbit")
        native.append(set(axes)|{projective(original[axes[0]])})
    check(len(set.union(*native))==144,"initial native support directions overlap")
    # Independently verify every physical origin and select the subset actually cited.
    source_files = [a.forest, *sorted(a.pencil_dir.glob("native4662-bare-signed-clauses-*.json"))[:3]]
    check([(p.name,hashlib.sha256(p.read_bytes()).hexdigest()) for p in source_files]
          == [tuple(row) for row in cert["source_files"]], "source corpus hashes")
    all_clauses=[]
    for order, path in enumerate(source_files):
        data=json.loads(path.read_text())
        if order==0:
            for row in data["records"]:
                L={literal(*e) for e in row["extra_signed_families"]}
                check_growth(original,L,row["initial_triple"],row["trace"],row["points"])
                all_clauses.append(L)
        else:
            for row in data["rows"]:
                L=set(row["cells"])
                check(L=={literal(*e) for e in row["signs"]},"pencil canonical signed cells")
                w=row["witness"]
                check_growth(original,L,w["seed"],w["joins"],w["points"])
                all_clauses.append(L)
    check(len(all_clauses)==471,"scope of physical corpus")
    clauses={q["index"]:all_clauses[q["index"]] for q in cert["physical_clauses"]}
    check(all(clauses[q["index"]]==set(q["canonical_cells"]) for q in cert["physical_clauses"]),
          "cited physical proof does not match native-case proof")
    keys={k for pair in cert["derived_binary_exclusions"] for k in pair["literals"]}
    # Only retain the four dozen relevant postings when streaming through all rows.
    carriers={k:{} for k in keys}
    by_signed_axis={divmod(k,2187):k for k in keys}
    check(int(next(lines))==59987,"predecessor count")
    count=0
    for line in lines:
        s,id,*flat=map(int,line.split())
        if (s,id) in {(0,189),(1,1492)}:
            continue
        count+=1
        row=dict(zip(flat[::2],flat[1::2]))
        check(len(row)==13 and len(flat)==26,"bad physical table")
        for cell in row.items():
            if cell in by_signed_axis:
                carriers[by_signed_axis[cell]][s,id]=row
    check(count==59985,"native coverage")
    result_counts={}
    for k,hits in carriers.items():
        d,t=divmod(k,2187)
        bearing=orbit(d,t)|{projective(t)}
        possible={s for s,S in enumerate(native) if S&bearing}
        check(len(possible)==1 and set(s for s,id in hits)==possible,"missing obligatory host")
    seen=set()
    for pair in cert["derived_binary_exclusions"]:
        a,b=pair["literals"]
        check(a<b and (a,b) not in seen,"duplicate result")
        seen.add((a,b))
        expected=set(product(carriers[a],carriers[b]))
        asserted=pair["cartesian_witnesses"]
        check(len(expected)==pair["first_carriers"]*pair["second_carriers"]==len(asserted),"wrong carrier multiplicity")
        for u,v,why in asserted:
            u,v=tuple(u),tuple(v)
            check((u,v) in expected,"duplicate/out-of-domain model pair")
            expected.remove((u,v))
            A,B=carriers[a][u],carriers[b][v]
            kind,*extra=why
            if kind=="shared nonshort axis":
                d,=extra
                check(u[0]!=v[0] and d in A and d in B and (A[d]!=0 or B[d]!=0),"missing unique-host obstruction")
            elif kind=="collinear short directions":
                x,y,z=extra
                zeros={1}|{d for row in (A,B) for d,t in row.items() if t==0}
                check(len({x,y,z})==3 and {x,y,z}<=zeros,"missing short directions")
                check(z in (projective(plus(x,y)),projective(plus(x,y,-1))),"not a projective line")
            elif kind=="new_clause":
                index,=extra
                physical={literal(d,t) for row in (A,B,original) for d,t in row.items()}
                check(clauses[index]<=physical,"prerequisite absent")
            else:
                raise ValueError("unrecognized case "+kind)
            result_counts[kind]=result_counts.get(kind,0)+1
        check(not expected,"missing physical pair")
    print(json.dumps({"native_rows":count,"binary_exclusions":len(seen),
                      "physical_clauses":len(clauses),"full_corpus_joins":25*len(all_clauses),"joins_in_used_clauses":25*len(clauses),
                      "carrier_pairs":sum(result_counts.values()),"reason_counts":result_counts}))

if __name__=="__main__":
    main()
