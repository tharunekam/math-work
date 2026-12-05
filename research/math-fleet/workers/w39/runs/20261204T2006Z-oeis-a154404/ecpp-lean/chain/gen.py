#!/usr/bin/env python3
"""Generate a namespaced ECPP row from normalized affine coordinates and verified inverses."""
import hashlib, json, sys, time
from pathlib import Path

def build(row, out):
    """Build one independent conditional and the literal segments used in it."""
    out=Path(out)
    out.mkdir(exist_ok=True, parents=True)
    index=int(row["row"])
    prefix_name=f"R{index:03d}"
    def renamed(text):
        return (text.replace("W39HardRow","W39"+prefix_name)
                .replace("HeadStates",prefix_name+"Data")
                .replace("HeadBlock",prefix_name+"Block")
                .replace("HeadProof",prefix_name+"Proof")
                .replace("head_prime","row_prime"))
    n,q,a,b,x,y,disc = [int(row[k]) for k in ("n","q","a","b","qx","qy","discInv")]
    if not (2<=index<=207 and 3<q<n and n%6 in (1,5)): raise ValueError("bad chain row")
    if (4*a*a*a+27*b*b)*disc % n != 1:
        raise ValueError("invalid discriminator unit")
    Q=(x,y)
    def on_curve(P):
        return P is None or (P[1]**2-P[0]**3-a*P[0]-b)%n == 0
    if not on_curve(Q):
        raise ValueError("off-curve initial point")
    def affine_add(P,T,inv):
        if P is None: return T
        if T is None: return P
        x,y=P
        u,v=T
        if x==u:
            if (y+v)%n==0: return None
            if y!=v: raise ValueError("uncertified branch")
            d,h=2*y%n,(3*x*x+a)%n
        else: d,h=(u-x)%n,(v-y)%n
        w=pow(d,-1,n)
        if d*w%n!=1: raise ValueError("incorrect inverse")
        inv.append(w)
        s=h*w%n
        z=(s*s-x-u)%n
        R=(z,(s*(x-z)-y)%n)
        if not on_curve(R): raise ValueError("off-curve result")
        return R
    def raw_point(P):
        return ".infinity" if P is None else f".affine {hex(P[0])} {hex(P[1])}"
    source_files={}
    def save(name,body):
        name=renamed(name)
        body=renamed(body)
        data=body.encode()
        (out/name).write_bytes(data)
        source_files[name]={"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
    tm=time.perf_counter()
    chunksize, per_module = 32,24
    bits=bin(q)[2:]
    states=["import SegmentCore\nnamespace W39HardRow\n"]
    for ident,val in (("subject",n),("child",q),("curveA",a),("curveB",b),("baseX",x),("baseY",y),("discU",disc),("sqrtBound",1<<((n.bit_length()+1)//2))):
        states.append(f"def {ident} : Nat := {hex(val)}\n")
    states.append("def base : Hex.ECPP.Point := .affine baseX baseY\n")
    states.append("def pt000 : Hex.ECPP.Point := .infinity\ndef pf000 : Nat := 0\n")
    R, prefix, total, mods, segs = None,0,0,[],[]
    for offset in range(0,len(bits),chunksize):
        i=offset//chunksize+1
        if (i-1)%per_module==0:
            body=["import HeadStates\nnamespace W39HardRow\n"]
            groupno=(i-1)//per_module+1
        word=bits[offset:offset+chunksize]
        k=len(word)
        w=int(word,2)
        inv=[]
        for bit in word:
            R=affine_add(R,R,inv)
            if bit=="1": R=affine_add(R,Q,inv)
        prefix=(prefix<<k)+w
        states.append(f"def pt{i:03d} : Hex.ECPP.Point := {raw_point(R)}\ndef pf{i:03d} : Nat := {hex(prefix)}\n")
        total += len(inv)
        vals="[\n  "+",\n  ".join(map(hex,inv))+"]"
        body.append(f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 3000000 in\ntheorem ok{i:03d} : W39Segment.Valid subject curveA curveB {w} base {k} pt{i-1:03d} pt{i:03d} := ⟨{vals}, rfl⟩\n#print axioms ok{i:03d}\n")
        segs.append({"index":i,"module":groupno,"offset":offset,"width":k,"word":w,"unit_inverses":len(inv)})
        if i%per_module==0 or offset+k==len(bits):
            name=f"HeadBlock{groupno:02d}"
            mods.append(name)
            save(name+".lean","".join(body)+"end W39HardRow\n")
    if R is not None or prefix!=q or total!=len(bits)+bits.count("1")-3: raise ValueError("failed scalar arithmetic")
    save("HeadStates.lean","".join(states)+"end W39HardRow\n")
    top="import ElementaryECPP\n"+"".join("import "+m+"\n" for m in mods)+"\nnamespace W39HardRow\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 5000000 in\n"
    top+="""theorem head_prime (hq : child.Prime) : subject.Prime := by
  apply W39ElementaryECPP.prime_of_reduced_torsion (q := child) (by decide) hq
  · have hs : subject.sqrt < sqrtBound := Nat.sqrt_lt'.2 (by decide)
    have hb : 2 * sqrtBound + 1 < child := by decide
    omega
  · intro p hpFact hp
    have hn : 0 < subject := by decide
    have hmod : subject % 6 = 1 ∨ subject % 6 = 5 := Or.inr (by decide)
    have hp3 := Hex.ECPP.prime_divisor_gt_three hpFact.out hp hmod
    have hd : (4 * curveA * curveA * curveA + 27 * curveB * curveB) * discU % subject = 1 := by decide
    have hc : Hex.ECPP.onCurve subject curveA curveB baseX baseY = true := by rfl
    obtain ⟨V, hv, hne⟩ := Hex.ECPP.startingPoint_rep hpFact.out hp3 hp hd hc
    have hbase : base.Rep p curveA curveB V := hv
    refine ⟨(Hex.ECPP.shortCurve p curveA curveB).toAffine, V, rfl, rfl, hne, ?_⟩
    have h000 : pt000.Rep p curveA curveB (pf000 • V) := by
      change (0 : Nat) • V = 0
      simp
"""
    for seg in segs:
        i=seg["index"]
        top+=f"    have h{i:03d} : pt{i:03d}.Rep p curveA curveB (pf{i:03d} • V) := W39Segment.advance hp hn hbase h{i-1:03d} ok{i:03d} (by rfl)\n"
    top+=f"    change child • V = 0 at h{len(segs):03d}\n    exact h{len(segs):03d}\n\n#print axioms head_prime\nend W39HardRow\n"
    if n%6==1: top=top.replace("Or.inr (by decide)","Or.inl (by decide)")
    save("HeadProof.lean",top)
    data={"row":index,"subject_bits":n.bit_length(),"child_bits":q.bit_length(),"generator_wall_s":round(time.perf_counter()-tm,3),"inverse_checks":total,"segments":segs,"blocks":[renamed(m) for m in mods],"data_module":prefix_name+"Data","proof_module":prefix_name+"Proof","namespace":"W39"+prefix_name,"files":source_files}
    (out/"generation.json").write_text(json.dumps(data,indent=2)+"\n")
    return data
