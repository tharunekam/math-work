"""Emit ordinary real polynomial proofs for each leaf of the heavy-path certificate."""
from fractions import Fraction as F
from itertools import combinations_with_replacement

N = 11
V = range(N)
I = [[int(i == j) for i in V] for j in V]
ONES = [1] * N
MASKS = [165,297,330,360,417,594,660,676,720,834,992,1029,1033,1034,1042,1044]
EDGES = [(0,1),(1,2),(2,3),(3,4),(0,4),(1,5),(4,5),(0,6),(2,6),(1,7),
         (3,7),(2,8),(4,8),(0,9),(3,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
PERM = [1,0,4,3,2,6,5,9,8,7,10]
PAIRS = list(combinations_with_replacement(V, 2))
def bits(m):
    return [(m >> i) & 1 for i in V]
def add(a, b, q=1):
    return [x+q*y for x,y in zip(a,b)]
def mul(a, q):
    return [x*q for x in a]
def product(a,b):
    return [a[i]*b[j]+(a[j]*b[i] if i != j else 0) for i,j in PAIRS]
def num(q):
    q=F(q)
    if q.denominator==1:
        return str(q.numerator) if q>=0 else f"({q.numerator})"
    return f"({q.numerator} / {q.denominator})"
def ssum(terms):
    return " + ".join(terms) or "0"
def term(q, x):
    return x if q==1 else f"{num(q)} * ({x})"
def form(row, w="w"):
    return ssum(term(q,f"{w} {i}") for i,q in enumerate(row) if q)
def energy(xs):
    return "2 * ("+ssum(f"({xs[i]}) * ({xs[j]})" for i,j in EDGES)+")"
BASE = I + [add(mul(ONES,F(2,5)),bits(m),-1) for m in MASKS] + [
    add(bits(643),ONES,-F(1,2)),add(I[0],I[1],-1)]
def header(imports):
    return ["import "+m for m in imports]+["","set_option maxHeartbeats 0","set_option maxRecDepth 100000","noncomputable section","namespace GPathReal",""]
def vec(xs):
    return "!["+ ", ".join(xs)+"]"
def common(dst):
    z=header(["Mathlib"])
    z+=["abbrev W := Fin 11 → ℝ","def mass (w : W) : ℝ := "+form(ONES),
        "def energy (w : W) : ℝ := "+energy([f"w {i}" for i in V]),
        "def Extreme (w h : W) : Prop := ∃ p : Fin 11, ∀ i, i ≠ p → h i = 0 ∨ h i = w i",
        "def Half (w : W) : Prop := ∃ h : W, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧ mass h = mass w / 2 ∧ Extreme w h ∧ energy h ≤ mass w ^ 2 / 25",
        "structure Bounds (w : W) : Prop where"]
    z += [f"  r{k} : 0 ≤ {form(r)}" for k,r in enumerate(BASE)]
    z += ["def reflect : Fin 11 → Fin 11 := "+vec(list(map(str,PERM))),
          "theorem invol (i : Fin 11) : reflect (reflect i) = i := by fin_cases i <;> rfl",
          "theorem mass_reflect (w : W) : mass (fun i => w (reflect i)) = mass w := by",
          f"  change {ssum(f'w {i}' for i in PERM)} = {form(ONES)}","  ring",
          "theorem energy_reflect (w : W) : energy (fun i => w (reflect i)) = energy w := by",
          "  change "+energy([f"w {i}" for i in PERM])+" = "+energy([f"w {i}" for i in V]),"  ring",
          "theorem unreflect {w : W} (hh : Half (fun i => w (reflect i))) : Half w := by",
          "  obtain ⟨h,hc,hm,⟨p,hp⟩,he⟩ := hh",
          "  refine ⟨fun i => h (reflect i), ?_, ?_, ⟨reflect p, ?_⟩, ?_⟩",
          "  · intro i","    simpa only [invol] using hc (reflect i)",
          "  · simpa only [mass_reflect] using (mass_reflect h).trans hm",
          "  · intro i hi","    have hne : reflect i ≠ p := by",
          "      intro heq","      exact hi ((invol i).symm.trans (congrArg reflect heq))",
          "    simpa only [invol] using hp (reflect i) hne",
          "  · simpa only [energy_reflect, mass_reflect] using (energy_reflect h).le.trans he",
          "end GPathReal"]
    (dst/"GPRealBase.lean").write_text("\n".join(z)+"\n")

def nn_sum(items):
    """Return the explicit sum and the Lean proof that the sum is nonnegative."""
    if not items:
        return "0","(le_refl (0 : ℝ))"
    expr,proof=items[0]
    for v,p in items[1:]:
        expr+=" + "+v
        proof=f"(add_nonneg {proof} {p})"
    return expr,proof
def weighted(q, expression, proof):
    assert q>0
    if q==1:
        return f"({expression})",proof
    return term(q,expression),f"(mul_nonneg (by norm_num : (0:ℝ) ≤ {num(q)}) {proof})"
def rowproof(i):
    return f"b.r{i}" if i<len(BASE) else f"s{i-len(BASE)}"
def cap_proof(items, rows, wanted):
    rem=list(wanted)
    used=[]
    for idx,q in items:
        q=F(q)
        if idx and q:
            i=idx+10
            rem=add(rem,rows[i],-q)
            used.append(weighted(q,form(rows[i]),rowproof(i)))
    assert all(x>=0 for x in rem)
    for i,q in enumerate(rem):
        if q:
            used.append(weighted(q,f"w {i}",rowproof(i)))
    val,pr=nn_sum(used)
    return ["    calc",f"      0 ≤ {val} := {pr}",f"      _ = {form(wanted)} := by ring"]

def leaf(z,node,rows):
    terms, actions = node
    z.append("  classical")
    z.append("  by_contra noHalf")
    en=[]
    used=[]
    mix=[]
    bad=[]
    rem=mul(product(ONES,ONES),F(1,25))
    for idx,(mask,pivot,q,lo,hi) in enumerate(actions):
        q=F(q)
        take=bits(mask)
        lower=add(mul(ONES,F(1,2)),take,-1)
        upper=add(I[pivot],lower,-1)
        xs=[list(I[i]) if take[i] else [0]*N for i in V]
        xs[pivot]=lower
        coords=[form(r) for r in xs]
        name=f"a{idx}"
        z.append(f"  let {name} : W := "+vec(coords))
        for tag,terms_,wanted in [("lo",lo,lower),("up",hi,upper)]:
            z.append(f"  have {tag}{idx} : 0 ≤ {form(wanted)} := by")
            z.extend(cap_proof(terms_,rows,wanted))
        z.append(f"  have bad{idx} : mass w ^ 2 / 25 < energy {name} := by")
        z.extend(["    apply lt_of_not_ge","    intro he",
                  f"    apply noHalf","    refine ⟨"+name+", ?_, ?_, ⟨"+str(pivot)+", ?_⟩, he⟩",
                  "    · intro i","      fin_cases i"])
        for j in V:
            if j==pivot:
                z.extend([f"      · change 0 ≤ {coords[j]} ∧ ({coords[j]}) ≤ w {j}",
                          f"        exact ⟨lo{idx}, by linarith only [up{idx}]⟩"])
            else:
                p=f"⟨b.r{j}, le_rfl⟩" if take[j] else f"⟨le_rfl, b.r{j}⟩"
                z.append(f"      · exact {p}")
        z.extend(["    · change "+ssum(f"({c})" for c in coords)+" = ("+form(ONES)+") / 2",
                  "      ring","    · intro i ne","      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (ne rfl).elim"])
        for i,j in EDGES:
            rem=add(rem,product(xs[i],xs[j]),-2*q)
        en.append(term(q,energy(coords)))
        mix.append(term(q,f"energy {name}"))
        bad.append(f"bad{idx}")
    for i,j,q in terms:
        q=F(q)
        rem=add(rem,product(rows[i],rows[j]),-q)
        if q:
            used.append(weighted(q,f"({form(rows[i])}) * ({form(rows[j])})",
                                 f"(mul_nonneg {rowproof(i)} {rowproof(j)})"))
    assert all(x>=0 for x in rem)
    for (i,j),q in zip(PAIRS,rem):
        if q:
            used.append(weighted(q,f"w {i} * w {j}",f"(mul_nonneg b.r{i} b.r{j})"))
    val,pr=nn_sum(used)
    z.extend([f"  have hmix : {ssum(mix)} ≤ mass w ^ 2 / 25 := by",
        "    apply sub_nonneg.mp","    calc",f"      0 ≤ {val} := {pr}",
        "      _ = _ := by",
        f"        change {val} = ({form(ONES)}) ^ 2 / 25 - ({ssum(en)})","        ring",
        f"  linarith only [hmix, {', '.join(bad)}]"])

def emit(tree,dst):
    common(dst)
    def visit(name,node,anc):
        args=" ".join(f"(s{i} : 0 ≤ {form(r)})" for i,r in enumerate(anc))
        childargs=" ".join(f"s{i}" for i in range(len(anc)))
        if node[0]=="b":
            _,a,q,l,r=node
            row=add(a,ONES,-F(q))
            visit(name+"L",l,anc+[row])
            visit(name+"R",r,anc+[mul(row,-1)])
            z=header([name+"L",name+"R"])
        else:
            z=header(["GPRealBase"])
        z.append(f"theorem {name} (w : W) (b : Bounds w) {args} : Half w := by")
        if node[0]=="b":
            z.extend([f"  by_cases hs : 0 ≤ {form(row)}",f"  · exact {name}L w b {childargs} hs",
                      f"  · apply {name}R w b {childargs}","    linarith only [hs]"])
        else:
            leaf(z,node[1],BASE+anc)
        z.append("end GPathReal")
        (dst/(name+".lean")).write_text("\n".join(z)+"\n")
    visit("GPRealRoot",tree,[])
    finish(dst)

def finish(dst):
    z=header(["GPRealRoot"])
    z+=["/-- Real sparse halves on the eleven labeled vertices of the Grötzsch graph.",
        "The sixteen independence bounds are for its maximal independent sets. -/",
        "theorem heavy_path_sparse_half (w : W) (hn : ∀ i, 0 ≤ w i) (hm : mass w = 1)"]
    z += [f"    (h{m} : {form(bits(m))} ≤ 2 / 5)" for m in MASKS]
    z+=["    (hh : 1 / 2 ≤ "+form(bits(643))+") :",
        "    ∃ h : W, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧ mass h = 1 / 2 ∧ Extreme w h ∧ energy h ≤ 1 / 25 := by",
        "  have heq : "+form(ONES)+" = 1 := hm","  have result : Half w := by",
        "    by_cases ho : w 1 ≤ w 0"]
    for refl,perm in [(False,list(V)),(True,PERM)]:
        words="(fun i => w (reflect i))" if refl else "w"
        tactic="apply unreflect" if refl else "apply GPRealRoot w"
        z.append("    · "+tactic)
        if refl:
            z.append("      apply GPRealRoot "+words)
        z.append("      constructor")
        for k,row in enumerate(BASE):
            actual=[0]*N
            for j,v in enumerate(perm):
                actual[v]=row[j]
            if k<N:
                z.append(f"      · exact hn {perm[k]}")
                continue
            if k<N+len(MASKS):
                m=MASKS[k-N]
                pm=sum(1<<perm[j] for j in V if (m>>j)&1)
                assert pm in MASKS
                hy=f"h{pm}, heq"
            elif k==len(BASE)-2:
                hy="hh, heq"
            else:
                hy="ho"
            # 'change' preserves the original ordering of summands after reflection.
            stated=ssum(term(c,f"w {perm[j]}") for j,c in enumerate(row) if c)
            z+=["      · change 0 ≤ "+stated,f"        linarith only [{hy}]"]
    z+=["  simpa only [Half, hm, one_pow] using result","end GPathReal"]
    (dst/"GPHeavyPath.lean").write_text("\n".join(z)+"\n")
