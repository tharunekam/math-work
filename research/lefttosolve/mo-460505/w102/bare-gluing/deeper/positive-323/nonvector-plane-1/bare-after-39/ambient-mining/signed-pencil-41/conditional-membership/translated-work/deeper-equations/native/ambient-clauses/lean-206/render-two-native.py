"""Render a Lean certificate for each verified support-19/33 ambient binary clause."""
from array import array
from hashlib import sha256
import json
import sys
from pathlib import Path
N=2187
def plus(x,y):return sum((x//3**i+y//3**i)%3*3**i for i in range(7))
def neg(x):return plus(x,x)
def axis(a,b):
    d=plus(a,neg(b));return min(d,neg(d))
def mem(cell):
    f,x=divmod(cell,N);return f"I.member (P {f}) {x}"
def block(rule,i,ids):
    p,n=rule["positive"],rule["negative"]
    fam=rule["families"]; centerp=N*p[0]+p[1];centern=N*n[0]+n[1]
    def split(e):
        f,x,y,z,d,s=e
        if ids[f*N+y]==rule["common_class"]:return f*N+y,f*N+z,False
        assert ids[f*N+z]==rule["common_class"];return f*N+z,f*N+y,True
    pu,pt,py=split(p);nu,nt,ny=split(n)
    positives=sorted(set([centerp,centern,pt]))
    head=[f"theorem support19_33_binary_{i:03d} {{Plane : Type}} (I : Incidence (Fin 2187) Plane)",
          "    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)"]
    head += [f"    (h{q} : {mem(q)})" for q in positives]
    if pu!=nu:head.append(f"    (sameCell : {mem(pu)} ↔ {mem(nu)})")
    head.append(f"    (outside : ¬ {mem(nt)})")
    left,right=[divmod(k,N) for k in fam]
    head[-1]+=f" : ¬ (D {left[0]} = {left[1]} ∧ D {right[0]} = {right[1]}) := by"
    body=["  intro simultaneous","  obtain ⟨signedA,signedB⟩ := simultaneous"]
    def use(e,name):
        f,x,y,z,d,t=e
        label=min(d,axis(0,plus(d,t)),axis(d,t))*N+t
        which=fam.index(label);cn=(left,right)[which][0];sign=["signedA","signedB"][which]
        if d!=cn:
            z0=plus(t,neg(cn));a,b=axis(cn,z0),axis(z0,0)
            assert d in [a,b]
            expr=f"(orbit_sides I D C E {cn} {z0} {cn} {t} {a} {b} {sign} (by decide)).{1 if d==a else 2}"
        else:expr=sign
        body.append(f"  have {name} := NativeBinary.line_membership_iff I D C E (P {f}) {x} {y} {z} {d} {t} h{N*f+x} {expr} (by decide)")
    use(p,"positiveLine");use(n,"negativeLine")
    body.append(f"  have fromPositive := positiveLine.{'mp' if py else 'mpr'} h{pt}")
    if pu==nu:inside="fromPositive"
    else:inside="(sameCell.mp fromPositive)"
    body.append(f"  exact outside (negativeLine.{'mpr' if ny else 'mp'} {inside})")
    return "\n".join(head+body)+"\n"
HELPER="""import CrossNativeBinary

namespace PlaneTranslateCertificate.JunctionFamily

theorem orbit_sides {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (x z : Fin 2187) (d t a b : Nat) (sgn : D d = t)
    (h : (0 : Fin 2187) ≠ x ∧ pairAxis 0 x.val = d ∧ thirdLabel t 0 x.val = z.val ∧
      tripleSum 0 x.val z.val = t ∧ pairAxis x.val z.val = a ∧ pairAxis z.val 0 = b) :
    D a = t ∧ D b = t := by
  obtain ⟨ne,ax,third,total,left,right⟩ := h
  obtain ⟨w,line,label⟩ := C.through 0 x ne
  change w.val = thirdLabel (D (pairAxis 0 x.val)) 0 x.val at label
  rw [ax,sgn] at label
  have exactThird : w = z := Fin.ext (label.trans third)
  have normalized : I.collinear 0 x z := exactThird ▸ line
  obtain ⟨_,u,v⟩ := E.sums 0 x z normalized
  rw [← left,← right]
  exact ⟨u.trans total,v.trans total⟩

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.orbit_sides
"""
def main():
    work=Path(sys.argv[1]);data=Path(sys.argv[2]).read_bytes();target=Path(sys.argv[3]);target.mkdir(parents=True,exist_ok=True)
    assert sha256(data).hexdigest()=="efcf2fe59a12ee0094869092c6f28072a06514974ad5835a9cc9a86a6dddba40"
    raw=(work/"export.groups").read_bytes();assert sha256(raw).hexdigest()=="ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93"
    ids=array("I");ids.frombytes(raw)
    if sys.byteorder!="little":ids.byteswap()
    r=json.loads(data)["clauses_on_matched_pairs"];assert len(r)==206
    (target/"NativeJunctionOrbit.lean").write_text(HELPER)
    for start in range(0,len(r),16):
        count=min(16,len(r)-start);end=start+count
        names=[f"PlaneTranslateCertificate.JunctionFamily.support19_33_binary_{i:03d}" for i in range(start,end)]
        file=f"NativeJunction{start:03d}To{end-1:03d}"
        text="import NativeJunctionOrbit\n\nnamespace PlaneTranslateCertificate.JunctionFamily\n\n"+"\n".join(block(r[i],i,ids) for i in range(start,end))+"\nend PlaneTranslateCertificate.JunctionFamily\n\n"+"".join("#print axioms "+x+"\n" for x in names)
        (target/(file+".lean")).write_text(text)
    print("rendered",len(r),"named clauses in 13 modules",flush=True)
if __name__=="__main__":main()
