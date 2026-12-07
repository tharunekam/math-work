"""Render four concrete signed-pencil contradictions from independently verified physical certificates."""
import collections
import json
import sys
from array import array
from hashlib import sha256
from pathlib import Path
N=2187
def add(a,b):return sum(((a//(3**i)+b//(3**i))%3)*3**i for i in range(7))
def neg(x):return add(x,x)
def sub(x,y):return add(x,neg(y))
def axis(x,y):
    d=sub(x,y);return min(d,neg(d))
def mem(c):
    f,x=divmod(c,N);return f"I.member (P {f}) {x}"
def render(keys,base,signs,r):
    t=r["assumption"][1];rows=r["steps"];geo=r["translated_planes"]
    left,right=geo["left"],geo["right"];shift=neg(geo["translation"])
    a=list(geo["shared"]);b=[add(x,shift) for x in a]
    assert len(a)==len(set(a))==4 and geo["contradiction"]==["outside-right",0]
    rel=set();true=set();false=set();used_sigs=set();graph=collections.defaultdict(list);body=[]
    def relterm(c):
        k=keys[c]
        if k==c:return "(Iff.rfl)"
        rel.add(c);return f"h{c}"
    def find(c,v):
        k=keys[c];q=collections.deque([(k,[])]);seen={k}
        while q:
            cur,trail=q.popleft()
            if base[cur]==v:break
            for other,name,rev in graph[cur]:
                if other not in seen:seen.add(other);q.append((other,trail+[(name,rev)]))
        else:raise ValueError((t,c,v,"missing physical anchor"))
        (true if v==1 else false).add(cur);term=f"m{cur}" if v==1 else f"n{cur}"
        for name,rev in reversed(trail):
            if v==1:term=f"({name}.{'mp' if rev else 'mpr'} {term})"
            else:term=f"(fun hx => {term} ({name}.{'mpr' if rev else 'mp'} hx))"
        if k!=c:
            equiv=relterm(c)
            term=f"({equiv}.mpr {term})" if v==1 else f"(fun hx => {term} ({equiv}.mp hx))"
        return term
    z=sub(t,41);a1=axis(41,z);a2=axis(z,0)
    body += [f"  have orbit := iparms I D C E 41 {z} {t} {a1} {a2} assumed (by decide)",
             f"  have s{a1} : D {a1} = {t} := orbit.1", f"  have s{a2} : D {a2} = {t} := orbit.2"]
    for i,(f,x,y,z,ax,total) in enumerate(rows):
        hx=find(f*N+x,1);ca=f*N+y;cb=f*N+z
        if ax==41 and total==t:sign="assumed"
        elif ax in (a1,a2) and total==t:sign=f"s{ax}"
        else:
            assert signs[ax]==total
            used_sigs.add((ax,total));sign=f"o{ax}"
        name=f"e{i}"
        body+=[f"  have {name} : {mem(keys[ca])} ↔ {mem(keys[cb])} :=",
               f"    {relterm(ca)}.symm.trans ((ipline I D C E (P {f}) {x} {y} {z} {ax} {total} {hx} {sign} (by decide)).trans {relterm(cb)})"]
        graph[keys[ca]].append((keys[cb],name,False));graph[keys[cb]].append((keys[ca],name,True))
    leftclaims=[find(left*N+x,1) for x in a]
    rightclaims=[find(right*N+x,1) for x in b]
    left0=find(left*N,1);out=find(right*N+shift,2)
    body += [f"  have move (x y : Fin 2187) (h : addDigits 7 {shift} x.val = y.val) : I.translatePoint {shift} x = y :=",
            f"    Fin.ext ((E.pointAction {shift} x).trans h)",
            f"  have inside : {mem(right*N+shift)} :=",
            "    transfer_of_four_translated_signed_points I D E "+f"(P {left}) (P {right}) {shift} "+" ".join(map(str,a+b+[0,shift])),
            "      "+" ".join(leftclaims+rightclaims),
            "      "+" ".join(f"(move {x} {y} (by decide))" for x,y in zip(a+[0],b+[shift])),
            "      (by decide) "+left0,
            f"  exact {out} inside"]
    hdr=[f"/-- Signed total {t} contradicts the indicated incidences of specimen 323. -/",
         f"theorem specimen323_excludes_41_{t} {{Plane : Type}} (I : Incidence (Fin 2187) Plane)",
         "    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)"]
    hdr += [f"    (h{c} : {mem(c)} ↔ {mem(keys[c])})" for c in sorted(rel)]
    hdr += [f"    (o{k} : D {k} = {s})" for k,s in sorted(used_sigs)]
    hdr += [f"    (m{k} : {mem(k)})" for k in sorted(true)]
    hdr += [f"    (n{k} : ¬ {mem(k)})" for k in sorted(false)]
    return "\n".join(hdr)+f" : D 41 ≠ {t} := by\n  intro assumed\n"+"\n".join(body)+"\n"

HEADER="""import FourSignedCommonPoints
import SignedThirdExclusion

namespace PlaneTranslateCertificate.FourPointPencil

private theorem ipthrough {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (x y z : Fin 2187) (d t : Nat)
    (ne : x ≠ y) (ax : pairAxis x.val y.val = d) (s : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.collinear x y z := by
  obtain ⟨w, col, hw⟩ := C.through x y ne
  rw [ax, s] at hw
  have same : w = z := Fin.ext (hw.trans third)
  exact same ▸ col

private theorem ipline {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (hx : I.member P x) (sign : D d = t)
    (h : x ≠ y ∧ pairAxis x.val y.val = d ∧ thirdLabel t x.val y.val = z.val ∧
      tripleSum x.val y.val z.val = t ∧ z ≠ x ∧ thirdLabel t z.val x.val = y.val) :
    I.member P y ↔ I.member P z := by
  obtain ⟨ne,ax,third,total,ne',third'⟩ := h
  have col := ipthrough I D C x y z d t ne ax sign third
  have rev := ((E.sums x y z col).2.2).trans total
  constructor
  · intro hy
    exact I.lineClosed P x y z ne hx hy col
  · intro hz
    exact I.lineClosed P z x y ne' hz hx (ipthrough I D C z x y _ t ne' rfl rev third')

private theorem iparms {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (y z : Fin 2187) (t a b : Nat)
    (sig : D 41 = t)
    (h : (0 : Fin 2187) ≠ y ∧ pairAxis 0 y.val = 41 ∧ thirdLabel t 0 y.val = z.val ∧
      tripleSum 0 y.val z.val = t ∧ pairAxis y.val z.val = a ∧ pairAxis z.val 0 = b) :
    D a = t ∧ D b = t := by
  obtain ⟨ne,ax,third,total,a',b'⟩ := h
  obtain ⟨_,wa,wb⟩ := E.sums 0 y z (ipthrough I D C 0 y z 41 t ne ax sig third)
  rw [← a', ← b']
  exact ⟨wa.trans total,wb.trans total⟩

"""
def main():
    w=Path(sys.argv[1]);packet=json.loads(Path(sys.argv[2]).read_text());target=Path(sys.argv[3])
    raw=(w/"export.groups").read_bytes();fl=(w/"physical-6118.bin").read_bytes()
    assert sha256(raw).hexdigest()==packet["classes_sha256"] and sha256(fl).hexdigest()==packet["flags_sha256"]
    indices=array("I");indices.frombytes(raw)
    if sys.byteorder!="little":indices.byteswap()
    base=bytearray(len(indices))
    for k,v in zip(indices,fl):
        if v:base[k]|=v
    signs={int(a):int(b) for a,b in (s.split() for s in (w/"native-initial.txt").read_text().splitlines())}
    text=HEADER+"\n".join(render(indices,base,signs,r) for r in packet["rows"])+"\nend PlaneTranslateCertificate.FourPointPencil\n\n"
    text+="".join(f"#print axioms PlaneTranslateCertificate.FourPointPencil.specimen323_excludes_41_{r['assumption'][1]}\n" for r in packet["rows"])
    target.write_text(text)
    print(len(text.encode()),sha256(text.encode()).hexdigest(),flush=True)
if __name__=="__main__":main()
