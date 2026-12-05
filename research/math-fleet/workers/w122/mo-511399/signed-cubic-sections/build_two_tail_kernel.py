"""Turn the slope elimination into closed integer polynomial identities checked by Lean."""
from math import gcd, lcm
from pathlib import Path
from flint import fmpq_poly as Poly
from slope_two_tails import f as raw_f, q as raw_q, r as raw_r

lines = [
    "import IntegerPolynomialReflection",
    "namespace SadowskiTwoTails",
    "open SadowskiPolynomial",
    "open SadowskiPolynomial.Formula",
    "set_option maxRecDepth 16000",
    "set_option maxHeartbeats 4000000",
    "",
]

def coefficients(p):
    return list(p.coeffs())

def primitive(p):
    if not p:
        return Poly([])
    den = lcm(*(int(x.q) for x in coefficients(p)))
    vals = [int(x * den) for x in coefficients(p)]
    content = gcd(*vals)
    return Poly([x // content for x in vals])

def integers(p):
    assert all(x.q == 1 for x in coefficients(p))
    return [int(x) for x in coefficients(p)]

def polynomial(name, p):
    vals = ", ".join(map(str, integers(p)))
    lines.append(f"def {name} : Formula := .data [{vals}]")

def integer(name, k):
    polynomial(name, Poly([k]))

def op(name, a, b):
    return f"(Formula.{name} {a} {b})"

def mul(a,b): return op("times",a,b)
def add(a,b): return op("plus",a,b)
def sub(a,b): return op("minus",a,b)

def ev(f,x="h"):
    return f"(Formula.eval {x} {f})"

def identity(label, f, g):
    lines.extend([f"theorem {label} (h : ℚ) : {ev(f)} = {ev(g)} :=",
                  f"  Formula.certificate {f} {g} (by decide) h", ""])

def normalized(rows):
    den = lcm(*(int(v.q) for p in rows for v in coefficients(p)))
    return [p * den for p in rows]

def euclidean_chain(tag, first, second, first_name, second_name):
    a,b = first,second
    an,bn = first_name,second_name
    step = 0
    deductions = []
    while b:
        q,r = divmod(a,b)
        if not r:
            break
        nxt = primitive(r)
        ratio = r.leading_coefficient() / nxt.leading_coefficient()
        den = lcm(int(ratio.q), *(int(c.q) for c in coefficients(q)))
        rn,qn,dn = (f"{tag}{v}{step}" for v in ["R","Q","D"])
        cn = f"{tag}C{step}"
        polynomial(rn,nxt)
        polynomial(qn,q*den)
        integer(dn,den)
        cv = int(ratio*den)
        integer(cn,cv)
        label = f"{tag}Step{step}"
        identity(label,mul(dn,an),add(mul(qn,bn),mul(cn,rn)))
        deductions.extend([
            f"  have hz_{rn} : {ev(rn)} = 0 := by",
            f"    have he := {label} h",
            f"    change {ev(dn)} * {ev(an)} = {ev(qn)} * {ev(bn)} + {ev(cn)} * {ev(rn)} at he",
            f"    rw [hz_{an}, hz_{bn}] at he",
            f"    have hc : {ev(cn)} ≠ 0 := by norm_num [{cn}, Formula.eval, value]",
            f"    exact (mul_eq_zero.mp (by simpa using he.symm)).resolve_left hc",
        ])
        a,b,an,bn = b,nxt,bn,rn
        step += 1
    return bn,b,deductions

f,q,r = map(normalized,[raw_f,raw_q,raw_r])
for tag,rows in [('f',f),('q',q),('r',r)]:
    for j,p in enumerate(rows):
        polynomial(f"{tag}{j}",p)

def horner(tag,count,var):
    result = ev(f"{tag}{count-1}")
    for k in reversed(range(count-1)):
        result = f"({ev(f'{tag}{k}')} + {var} * {result})"
    return result

for name,tag,count in [('first','f',3),('second','q',4),('third','r',4)]:
    lines.append(f"def {name} (h y : ℚ) : ℚ := {horner(tag,count,'y')}")

C,B,A=f
def linearize(tag,g):
    d,c,b,a=g
    s=b*A-a*B
    u=A*A*d-s*C
    v=A*(A*c-a*C)-s*B
    un,vn=tag+"U",tag+"V"
    polynomial(un,u);polynomial(vn,v)
    sform=sub(mul(tag+'2','f2'),mul(tag+'3','f1'))
    uform=sub(mul(mul('f2','f2'),tag+'0'),mul(sform,'f0'))
    vform=sub(mul('f2',sub(mul('f2',tag+'1'),mul(tag+'3','f0'))),mul(sform,'f1'))
    identity(un+'Eq',un,uform);identity(vn+'Eq',vn,vform)
    return u,v

u,v=linearize('q',q); w,z=linearize('r',r)
cross=u*z-v*w
e1=A*u*u-B*u*v+C*v*v
e2=A*w*w-B*w*z+C*z*z
def eliminant(u,v):
    return add(sub(mul('f2',mul(u,u)),mul('f1',mul(u,v))),mul('f0',mul(v,v)))
for name,p,form in [('cross',cross,sub(mul('qU','rV'),mul('qV','rU'))),
                    ('eqOne',e1,eliminant('qU','qV')),('eqTwo',e2,eliminant('rU','rV'))]:
    polynomial(name,p);identity(name+'Eq',name,form)

g1,p1,steps1=euclidean_chain('one',cross,e1,'cross','eqOne')
g2,p2,steps2=euclidean_chain('two',p1,e2,g1,'eqTwo')
h=Poly([0,1])
wanted=(h-9)*Poly([1089,330,5])**2*(h-33)**8
ratio=p2.leading_coefficient()/wanted.leading_coefficient()
assert p2==wanted*ratio
polynomial('hminusNine',h-9);polynomial('hminusThirtyThree',h-33)
polynomial('positiveQuad',Poly([1089,330,5]))
integer('ratioNum',int(ratio.p));integer('ratioDen',int(ratio.q))
square=mul('positiveQuad','positiveQuad')
p33='hminusThirtyThree'
for _ in range(3):p33=mul(p33,p33)
identity('factorization',mul('ratioDen',g2),mul('ratioNum',mul('hminusNine',mul(square,p33))))

lines.extend([
"private theorem pseudo (C B A d c b a u v h y : ℚ)",
"    (hf : C + y*(B+y*A)=0) (hg : d+y*(c+y*(b+y*a))=0)",
"    (hu : u=A*A*d-(b*A-a*B)*C) (hv : v=A*(A*c-a*C)-(b*A-a*B)*B) :",
"    u+v*y=0 := by",
"  rw [hu,hv]",
"  linear_combination A^2*hg-(A*a*y+b*A-a*B)*hf",
"",
"private theorem removeY (A B C u v y : ℚ) (hf : C+y*(B+y*A)=0) (hu : u+v*y=0) :",
"    A*(u*u)-B*(u*v)+C*(v*v)=0 := by",
"  have hh : u = -(v*y) := by linarith",
"  rw [hh]",
"  linear_combination v^2*hf",
"",
"theorem nonzero_direction (h y : ℚ) (hn : 0 ≤ h)",
"    (hf : first h y = 0) (hq : second h y = 0) (hr : third h y = 0) :",
"    h=9 ∧ y=1/144 := by",
])
for tag,g in [('q','hq'),('r','hr')]:
    lines.extend([f"  have h_{tag} : {ev(tag+'U')}+{ev(tag+'V')}*y=0 :=",
       f"    pseudo _ _ _ _ _ _ _ _ _ h y hf {g} ({tag}UEq h) ({tag}VEq h)"])
lines.extend([
f"  have hz_cross : {ev('cross')}=0 := by",
"    rw [crossEq]",
f"    change {ev('qU')}*{ev('rV')}-{ev('qV')}*{ev('rU')}=0",
f"    linear_combination {ev('rV')}*h_q-{ev('qV')}*h_r",
f"  have hz_eqOne : {ev('eqOne')}=0 := (eqOneEq h).trans (removeY _ _ _ _ _ y hf h_q)",
f"  have hz_eqTwo : {ev('eqTwo')}=0 := (eqTwoEq h).trans (removeY _ _ _ _ _ y hf h_r)",
]+steps1+steps2+[
"  have hfac := factorization h",
f"  have hzero := hz_{g2}",
f"  change {ev('ratioDen')}*{ev(g2)} = _ at hfac",
"  rw [hzero, mul_zero] at hfac",
"  by_cases h9 : h=9",
"  · subst h",
"    constructor",
"    · rfl",
"    · norm_num [first, third, f0, f1, f2, r0, r1, r2, r3, Formula.eval, value] at hf hr",
])
def at_value(rows,t):
    return Poly([p(t) for p in rows])
def rat_literal(z):
    return f"(({int(z.p)} : ℚ) / {int(z.q)})"
def scalar_horner(poly):
    s="(0 : ℚ)"
    for c in reversed(coefficients(poly)):
        s=f"({rat_literal(c)}+y*{s})"
    return s
common,scoef,tcoef=at_value(f,9).xgcd(at_value(r,9))
assert common==Poly([-1,144])/144
lines.append(f"      linear_combination {scalar_horner(scoef)}*hf + {scalar_horner(tcoef)}*hr")
lines.extend([
"  · by_cases h33 : h=33",
"    · subst h",
"      norm_num [first, f0, f1, f2, Formula.eval, value] at hf",
"    · exfalso",
"      have n9 : (hminusNine.eval h) ≠ 0 := by",
"        have e : hminusNine.eval h = h-9 := by simp [hminusNine, Formula.eval, value] <;> ring",
"        rw [e]", "        exact sub_ne_zero.mpr h9",
"      have n33 : (hminusThirtyThree.eval h) ≠ 0 := by",
"        have e : hminusThirtyThree.eval h = h-33 := by simp [hminusThirtyThree, Formula.eval, value] <;> ring",
"        rw [e]", "        exact sub_ne_zero.mpr h33",
"      have nq : positiveQuad.eval h ≠ 0 := by",
"        have e : positiveQuad.eval h = 1089+330*h+5*h^2 := by simp [positiveQuad, Formula.eval, value] <;> ring",
"        rw [e]",
"        positivity",
"      have nr : ratioNum.eval h ≠ 0 := by norm_num [ratioNum, Formula.eval, value]",
"      apply (show _ ≠ (0 : ℚ) from ?_) hfac.symm",
"      change ratioNum.eval h * (hminusNine.eval h * ((positiveQuad.eval h * positiveQuad.eval h) * _)) ≠ 0",
"      repeat' first | apply mul_ne_zero | exact nr | exact nq | exact n9 | exact n33",
"",
"theorem zero_direction (y : ℚ) (hf : first 0 y = 0) (hr : third 0 y = 0) : False := by",
"  norm_num [first, third, f0, f1, f2, r0, r1, r2, r3, Formula.eval, value] at hf hr",
"  have hz : (1 : ℚ) = 0 := by",
])
common,scoef,tcoef=at_value(f,0).xgcd(at_value(r,0))
assert common==1
lines.extend([f"    linear_combination {scalar_horner(scoef)}*hf + {scalar_horner(tcoef)}*hr",
              "  norm_num at hz", "", "#print axioms nonzero_direction",
              "#print axioms zero_direction", "end SadowskiTwoTails"])
Path("TwoTailElimination.lean").write_text("\n".join(lines)+"\n")
