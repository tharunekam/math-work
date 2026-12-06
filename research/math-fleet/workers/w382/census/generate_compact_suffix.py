"""Produce physical interval upper certificates from genuine four-point obstructions."""
from pathlib import Path
import json
caps={1:1,4:3,5:4,7:5,12:8,14:9,16:10,18:11,20:12,22:13,23:14}
widths=set(caps)-{1}
def base():
 return '''/-- Sharp interval bounds needed by the physical suffix proof. -/
structure SmallCaps (s : Nat → Bool) : Prop where
'''+''.join(f'  width{n} (a : Nat) (fits : a+{n} ≤ 90) : count s a {n} ≤ {caps[n]}\n' for n in sorted(widths))+'''
theorem omitSite {s : Nat → Bool} {a n b : Nat} (absent : s a = false)
    (tail : count s (a+1) n ≤ b) : count s a (n+1) ≤ b := by
  simpa only [count, absent, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using tail

theorem allowSite {s : Nat → Bool} {a n b : Nat}
    (tail : count s (a+1) n ≤ b) : count s a (n+1) ≤ b+1 := by
  rw [count]
  split <;> omega

theorem joinIntervals {s : Nat → Bool} {a n m k l : Nat}
    (one : count s a n ≤ k) (two : count s (a+n) m ≤ l) :
    count s a (n+m) ≤ k+l := by rw [count_append]; exact Nat.add_le_add one two
'''
def generate(w,upper):
    universe=((1<<90)-1)^((1<<45)-1)
    aps=[(a,d,tuple(a+k*d for k in range(4))) for d in range(1,30) for a in range(90-3*d)]
    rows=[(a,d,word) for a,d,word in aps if all(j>=45 or w>>j&1 for j in word)]
    edges=[(sum(1<<j for j in word if j>=45),a,d,word) for a,d,word in rows]
    assert all(v for v,_,_,_ in edges)
    used=set(); program=[]; treenodes=0; leaves=0
    def capacity(v):
        dp=[(0,[])]+[(999,[]) for _ in range(45)]
        for i in range(45):
            for n in [1,*sorted(widths)]:
                if i+n>45: continue
                local=(v>>(45+i))% (1<<n)
                val=min(caps[n],local.bit_count())
                if dp[i][0]+val<dp[i+n][0]:
                    dp[i+n]=(dp[i][0]+val,dp[i][1]+[(45+i,n,local,val)])
        return dp[-1]
    def rec(v,picked,absent,depth):
        nonlocal treenodes, leaves
        treenodes+=1
        rem=[(e&~picked,a,d,word) for e,a,d,word in edges if not(e&~(v|picked))]
        assert all(e for e,a,d,r in rem)
        obs={e.bit_length()-1:(a,d,word) for e,a,d,word in reversed(rem) if e.bit_count()==1}
        off=sum(1<<j for j in obs)
        v &= ~off
        val,parts=capacity(v|picked)
        margin='  '*depth
        if val>upper:
            candidates=[j for j in range(45,90) if v>>j&1]
            gain=lambda j:sum(8**(4-e.bit_count()) for e,a,d,word in rem if e&(1<<j) and not(e&~v))
            j=max(candidates,key=gain)
            # Each subtree retains all forced absences with their actual four-term reasons.
            program.append(chr(49+j-45))
            assert j not in absent
            inherited=absent|{i:r for i,r in obs.items() if i not in absent}
            a=rec(v^(1<<j),picked,inherited|{j:None},depth+1)
            b=rec(v^(1<<j),picked|1<<j,inherited,depth+1)
            return [margin+f'cases h{j} : s {j} with',margin+'| false =>',*a,margin+'| true =>',*b]
        program.append("0")
        leaves+=1
        pro=[]; proof=None; length=0
        known_off=absent|obs
        def off_arg(j):
            if known_off[j] is None:return f'h{j}'
            a,d,row=known_off[j]
            terms=[]
            for i in row:
                if i==j:terms.append('on')
                elif i<45:used.add(i);terms.append(f'left{i}')
                else:assert picked>>i&1;terms.append(f'h{i}')
            pro.extend([margin+f'have off{j} : s {j} = false := by',margin+'  apply Bool.eq_false_iff.mpr',margin+'  intro on',margin+f'  exact free {a} {d} (by decide) (by decide) '+' '.join(terms)])
            return f'off{j}'
        for a,n,local,b in reversed(parts):
            if b<local.bit_count():
                expr=f'(bounds.width{n} {a} (by decide))'
            else:
                expr=f'(show count s {a+n} 0 ≤ 0 from Nat.le_refl 0)'
                for i in reversed(range(n)):
                    expr=f'(allowSite (a := {a+i}) {expr})' if local>>i&1 else f'(omitSite (a := {a+i}) {off_arg(a+i)} {expr})'
            proof=expr if proof is None else f'(joinIntervals (a := {a}) (n := {n}) (m := {length}) {expr} {proof})'
            length+=n
        assert length==45
        return [*pro,margin+'exact Nat.le_trans '+proof+f' (by decide : {val} ≤ {upper})']
    body=rec(universe,0,{},1)
    name=f'physical{w}'
    head=[f'theorem {name} {{s : Nat → Bool}} (free : Free s 90) (bounds : SmallCaps s)',f'    (left : ∀ i, i < 45 → ({w} : Nat).testBit i = true → s i = true) :',f'    count s 45 45 ≤ {upper} := by']
    head.extend(f'  have left{i} := left {i} (by decide) (by decide)' for i in sorted(used))
    return '\n'.join(head+body)+'\n',dict(left=w,upper=upper,nodes=treenodes,leaves=leaves,program="".join(program))

PILOT=[16293641531523,25089734553731,29487781064835,31651149361283,31686804320387,31719852060803]
DENSE=[31804531573431,32608170874599]
def emit(build,dense_programs):
    build.mkdir(parents=True,exist_ok=True)
    def write(name,source):
        (build/(name+".lean")).write_text(source,encoding="utf-8",newline="\n")
    ns="Erdos142Interval90.PhysicalCaps"
    foot="\nend "+ns+"\n"
    def header(deps):
        return "".join("import "+d+"\n" for d in deps)+"namespace "+ns+"\nopen FourTermInterval\n"
    write("PhysicalCapsCore",header(["WindowBound90"])+base()+foot)
    genuine = ["import PhysicalCapsCore", "import ForwardCap44", "namespace "+ns,
        "open FourTermInterval FourTermInterval.Capped",
        "theorem smallCaps {s : Nat → Bool} (free : Free s 90) : SmallCaps s := by",
        "  constructor"]
    for n in sorted(widths):
        genuine.extend(["  · intro a fits", f"    exact bound_sound ForwardCap44.all free a {n} fits"])
    write("PhysicalCapsGenuine", "\n".join(genuine)+foot)
    regions=[]
    for w in DENSE+PILOT:
        proof,record=generate(w,16 if w in DENSE else 19)
        if w in DENSE:
            assert record["program"]==dense_programs[w]
        name=f"PhysicalCaps{w}"
        write(name,header(["PhysicalCapsCore"])+proof+foot)
        regions.append(record)
    deps=["Extrema","PhysicalCapsGenuine",*[f"PhysicalCaps{w}" for w in DENSE+PILOT]]
    summary=[header(deps),"open FourTermInterval.Extrema"]
    for row in regions:
        w,bound=row["left"],row["upper"]
        summary.extend([f"theorem bound{w} {{s : Nat → Bool}} (free : Free s 90)",
            f"    (fixed : mask s 0 45 = {w}) : count s 45 45 ≤ {bound} := by",
            f"  apply physical{w} free (smallCaps free)", "  intro i inside on",
            "  have bit := mask_testBit s 0 45 i inside", "  rw [fixed, Nat.zero_add] at bit",
            "  exact bit.symm.trans on",""])
    write("PhysicalEight","\n".join(summary)+foot)
    return regions
