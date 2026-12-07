"""Generate transparent real-polynomial proofs for all 625 signatures of a collinear 012324 anchor.
Every polynomial coefficient is a Python Fraction; stock Lean independently checks each identity.
Usage: python3 emit-collinear-five-anchor.py OUTPUT_DIRECTORY
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm
from pathlib import Path
import json
import sys

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)

def trim(p):
    p = [Q(x) for x in p]
    while p and p[-1] == 0:
        p.pop()
    return p

def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])

def scale(k,a):
    return trim([k*x for x in a])

def sub(a,b):
    return add(a,scale(-1,b))

def mul(a,b):
    c = [Q(0)]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return trim(c)

def divide(a,b):
    a, b = trim(a), trim(b)
    assert b
    poly = [Q(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        power = len(a)-len(b)
        k = a[-1]/b[-1]
        poly[power] += k
        a = sub(a,[0]*power+scale(k,b))
    return trim(poly), a

def exact(a,b):
    q,r = divide(a,b)
    assert not r
    return q

def extended(a,b):
    g,h = trim(a), trim(b)
    A,B,C,D = [Q(1)],[],[],[Q(1)]
    while h:
        q,r = divide(g,h)
        g,h = h,r
        A,C = C,sub(A,mul(q,C))
        B,D = D,sub(B,mul(q,D))
    assert g
    k = 1/g[-1]
    g,A,B = scale(k,g),scale(k,A),scale(k,B)
    assert g==add(mul(A,a),mul(B,b))
    return g,A,B

def divisors(x):
    return [i for i in range(1,abs(x)+1) if x%i==0]

def factors(p):
    assert p and p[-1]==1
    if len(p)==1:
        return []
    if len(p)==2:
        return [p]
    if not p[0]:
        return [[Q(0),Q(1)]]+factors(p[1:])
    denominator = lcm(*(q.denominator for q in p))
    ints = [int(q*denominator) for q in p]
    divisor = gcd(*ints)
    ints = [v//divisor for v in ints]
    for n,d,sgn in product(divisors(ints[0]),divisors(ints[-1]),[-1,1]):
        if gcd(n,d)!=1:
            continue
        linear = [Q(sgn*n,d), Q(1)]
        q,r = divide(p,linear)
        if not r:
            return [linear]+factors(q)
    assert len(p)<=4
    return [p]

def number(x):
    x=Q(x)
    if x.denominator!=1:
        return "("+str(x.numerator)+" / "+str(x.denominator)+" : ℝ)"
    return str(x.numerator) if x.numerator>=0 else "("+str(x.numerator)+")"

def expression(a):
    terms = []
    for i,c in enumerate(a):
        if not c:
            continue
        power = "" if i==0 else ("t" if i==1 else "t^"+str(i))
        terms.append(number(c) if not i else power if c==1 else number(c)+"*"+power)
    return "("+(" + ".join(terms) or "0")+")"

T=[0,1]
T2=[0,0,1]
S=list(map(trim,[[1],[4],T2,[1,-2,1],[4,-4,1]]))
real=["(1 : ℝ)","(4 : ℝ)","t^2","(t-1)^2","(t-2)^2"]
prefix = "Erdos132.TwelveSingleton.CollinearFiveAnchor"
foundation="""import Mathlib

namespace Erdos132.TwelveSingleton.CollinearFiveAnchor

def value (t : ℝ) : Fin 5 → ℝ := ![1,4,t^2,(t-1)^2,(t-2)^2]

structure Separate (t : ℝ) : Prop where
  positive : ∀i : Fin 5, 0 < value t i
  injective : Function.Injective (value t)

def firstEquation (t : ℝ) (a b d : Fin 5) :=
  value t a + value t d - 2*value t b - 2

def secondEquation (t : ℝ) (a b e : Fin 5) :=
  value t e - value t a + t*(value t a-value t b+1)-t^2

def height (t : ℝ) (a b : Fin 5) :=
  4*value t a-(value t a-value t b+1)^2

end Erdos132.TwelveSingleton.CollinearFiveAnchor
"""
(out/"CollinearFiveAnchorBase.lean").write_text(foundation)
stats = {"signatures":0,"gcd_degrees":{},"permitted_parameters":{}}
allpages = []
for a,b in product(range(5),repeat=2):
    mod = f"CollinearFiveAnchor{a}{b}"
    body = ["import CollinearFiveAnchorBase","",f"namespace {prefix}","","set_option maxHeartbeats 0",""]
    for d,e in product(range(5),repeat=2):
        x2 = add(sub(S[a],S[b]),[1])
        H = sub(scale(4,S[a]),mul(x2,x2))
        F = sub(add(S[a],S[d]),add(scale(2,S[b]),[2]))
        G = sub(add(sub(S[e],S[a]),mul(T,x2)),T2)
        g,A,B = extended(F,G)
        fact = factors(g)
        recon = [Q(1)]
        for u in fact:
            recon = mul(recon,u)
        assert recon==g
        stats["signatures"]+=1
        degree = str(len(g)-1)
        stats["gcd_degrees"][degree]=stats["gcd_degrees"].get(degree,0)+1
        title=f"p{a}{b}{d}{e}"
        body.extend([f"private theorem {title} (t : ℝ) (good : Separate t)",
            f"    (hf : firstEquation t {a} {b} {d}=0) (hg : secondEquation t {a} {b} {e}=0) :",
            f"    height t {a} {b}=0 := by",
            f"  change {real[a]}+{real[d]}-2*{real[b]}-2=0 at hf",
            f"  change {real[e]}-{real[a]}+t*({real[a]}-{real[b]}+1)-t^2=0 at hg",
            f"  change 4*{real[a]}-({real[a]}-{real[b]}+1)^2=0"])
        # Right-associated products make the elementary integral-domain splitting explicit.
        def term(fs):
            return "1" if not fs else expression(fs[0]) if len(fs)==1 else expression(fs[0])+"*("+term(fs[1:])+")"
        body.extend([f"  have roots : ({term(fact)} : ℝ)=0 := by",
            f"    linear_combination {expression(A)} * hf + {expression(B)} * hg"])
        if not fact:
            body.append("  norm_num at roots")
        else:
            def resolve(fs,source,ind):
                head=fs[0]
                if len(fs)>1:
                    body.append(ind+"rcases mul_eq_zero.mp "+source+" with hit | remaining")
                    body.append(ind+"·")
                    subindent=ind+"  "
                else:
                    body.append(ind+f"have hit := {source}")
                    subindent=ind
                chosen=False
                for k in range(5):
                    if not divide(S[k],head)[1]:
                        body.extend([subindent+"apply False.elim",subindent+f"apply (ne_of_gt (good.positive {k}))",
                          subindent+f"change {real[k]}=0",subindent+f"linear_combination {expression(exact(S[k],head))} * hit"])
                        chosen=True
                        break
                if not chosen:
                    for i,j in ((i,j) for i in range(5) for j in range(i+1,5)):
                        collision=sub(S[i],S[j])
                        if not divide(collision,head)[1]:
                            body.extend([subindent+"apply False.elim",
                              subindent+f"apply (good.injective.ne (by decide : ({i}:Fin 5)≠{j}))",
                              subindent+f"change {real[i]}={real[j]}",
                              subindent+f"linear_combination {expression(exact(collision,head))} * hit"])
                            chosen=True
                            break
                if not chosen:
                    q=exact(H,head)
                    body.append(subindent+f"linear_combination {expression(q)} * hit")
                    assert len(head)==2
                    troot=str(-head[0])
                    stats["permitted_parameters"].setdefault(troot,[]).append([a,b,d,e])
                if len(fs)>1:
                    body.append(ind+"·")
                    resolve(fs[1:],"remaining",ind+"  ")
            resolve(fact,"roots","  ")
        body.append("")
    public=f"pair{a}{b}"
    body.extend([f"theorem {public} (t : ℝ) (good : Separate t) (d e : Fin 5)",
      f"    (hf : firstEquation t {a} {b} d=0) (hg : secondEquation t {a} {b} e=0) :",
      f"    height t {a} {b}=0 := by","  fin_cases d <;> fin_cases e"])
    for d,e in product(range(5),repeat=2):
        body.append(f"  · exact p{a}{b}{d}{e} t good hf hg")
    body.extend(["",f"end {prefix}","",f"#print axioms {prefix}.{public}",""])
    (out/(mod+".lean")).write_text("\n".join(body))
    allpages.append(mod)
final=[f"import {p}" for p in allpages]+["",f"namespace {prefix}","",
 "theorem height_eq_zero (t : ℝ) (good : Separate t) (a b d e : Fin 5)",
 "    (hf : firstEquation t a b d=0) (hg : secondEquation t a b e=0) : height t a b=0 := by",
 "  fin_cases a <;> fin_cases b"]
for a,b in product(range(5),repeat=2):
    final.append(f"  · exact pair{a}{b} t good d e hf hg")
final+=["","/-- Normalized anchors have real abscissas 0,1,2,t. Any additional site has zero ordinate. -/",
 "theorem no_vertical_extension (t x y : ℝ) (good : Separate t) (a b d e : Fin 5)",
 "    (ha : x^2+y^2=value t a) (hb : (x-1)^2+y^2=value t b)",
 "    (hd : (x-2)^2+y^2=value t d) (he : (x-t)^2+y^2=value t e) : y=0 := by",
 "  have f : firstEquation t a b d=0 := by unfold firstEquation; rw [←ha,←hb,←hd]; ring",
 "  have g : secondEquation t a b e=0 := by unfold secondEquation; rw [←ha,←hb,←he]; ring",
 "  have h := height_eq_zero t good a b d e f g","  unfold height at h",
 "  rw [←ha,←hb] at h","  apply sq_eq_zero_iff.mp","  ring_nf at h","  nlinarith",
 "",f"end {prefix}","",f"#print axioms {prefix}.height_eq_zero",f"#print axioms {prefix}.no_vertical_extension",""]
(out/"CollinearFiveAnchor.lean").write_text("\n".join(final))
assert stats["signatures"]==625
assert sorted(stats["permitted_parameters"])==sorted(["-3","5","-1/2","5/2","2/3","4/3"])
(out/"collinear-five-signatures.json").write_text(json.dumps(stats,indent=2)+"\n")
