"""Build the mathematically stated distance groups and positive-seed reductions for upstream."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re

from ear_cases import choices, shape
from oriented_ears import mask_of, reflect
from reduction_packet import REDUCTION, qualified, bundle


def namespace(rid):
    return "OMA."+qualified(rid)


def target_of(step):
    rid,num=step.rsplit(".H",1)
    return namespace(rid)+".H"+num


def graph_arguments(d):
    return ("  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),\n"
            f"    G.Connected → G.dist a b = {d} → Fintype.card V ≤ 21 →\n"
            "    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →\n"
            "    G.degree a ≤ 2 → G.degree b ≤ 2 →\n"
            "    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →")


CONCLUSION="    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G"
BIND="V _ G _ a b conn distance cap floor ordinary atA atB near"
PASS="V G a b conn distance cap floor ordinary atA atB near"


def seed(d,m):
    """The explicit positive subgraph, with names zero and one for the exceptions."""
    path=[0,*range(2,d+1),1]
    pairs=list(zip(path,path[1:]))
    group=d+1
    for i,v in enumerate(path):
        if i and not (m>>(i-1))&1:group+=1
        pairs.append((v,group))
    n=group+1
    links="["+", ".join(f"({u},{v})" for u,v in pairs)+"]"
    return (f"(∃ xs : List V, xs.length = {n} ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧\n"
            f"      ∀ e ∈ ({links} : List (ℕ × ℕ)),\n"
            f"        e.1 < {n} ∧ e.2 < {n} ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))")


def group_prop(d,patterns):
    q=graph_arguments(d)
    if patterns:q+="\n    ("+" ∨\n     ".join(seed(d,m) for m in patterns)+") →"
    return q+"\n"+CONCLUSION


def intro_reduction(step,graphs,imports=()):
    rid=step+".R1"
    parent=step.rsplit(".H",1)[0]
    out=["import OMAReductions."+qualified(parent),*["import "+m for m in imports],"",
         "namespace "+namespace(rid), "", "open SimpleGraph",""]
    for i,(comment,statement) in enumerate(graphs,1):
        out.extend(["/-- "+comment+" -/",f"def H{i} : Prop :=",statement,""])
    return rid,out


def main_header(step,k):
    return "theorem main : "+" → ".join(f"H{i}" for i in range(1,k+1))+" → "+target_of(step)+" := by"


def distance_partition(step,distances):
    groups=[(f"The connected case with exceptional vertices at distance {d}.",group_prop(d,[])) for d in distances]
    rid,out=intro_reduction(step,groups)
    out.extend([main_header(step,len(distances)),"  intro "+" ".join(f"case{d}" for d in distances)+
                " V _ G _ a b conn lower upper cap floor ordinary atA atB near",
                "  have options : "+" ∨ ".join(f"G.dist a b = {d}" for d in distances)+" := by omega",
                "  rcases options with "+" | ".join(f"h{d}" for d in distances)])
    for d in distances:
        out.append(f"  · exact case{d} V G a b conn h{d} cap floor ordinary atA atB near")
    return rid,"\n".join(out+["","end "+namespace(rid),""])


def mask_partition(step,d,patterns):
    groups=[(f"The positive graph with exterior-neighbor matching {m} along a distance-{d} path.",group_prop(d,[m])) for m in patterns]
    rid,out=intro_reduction(step,groups)
    out.extend([main_header(step,len(patterns)),"  intro "+" ".join(f"case{m}" for m in patterns)+" "+BIND+" seed",
                "  rcases seed with "+" | ".join(f"placement{m}" for m in patterns)])
    for m in patterns:out.append(f"  · exact case{m} {PASS} placement{m}")
    return rid,"\n".join(out+["","end "+namespace(rid),""])


def geometry_signature(d):
    return [
        "(path outside : ℕ → V)",
        "(left : path 0 = a)",f"(right : path {d} = b)",
        f"(step : ∀ i < {d}, G.Adj (path i) (path (i+1)))",
        f"(distinct : ∀ i ≤ {d}, ∀ j ≤ {d}, path i = path j → i = j)",
        f"(separate : ∀ i ≤ {d}, ∀ j ≤ {d}, outside i ≠ path j)",
        f"(attached : ∀ i ≤ {d}, G.Adj (path i) (outside i))",
        f"(close : ∀ i ≤ {d}, ∀ j ≤ {d}, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)"]


def explicit_shape(d,fixed):
    m=mask_of(fixed)
    src=shape(d,fixed)
    replacement="\n    ".join(geometry_signature(d))
    src=src.replace(f"(e : PathEars G a b {d})",replacement)
    src=src.replace(f"EarSeed G a b {d} {m} := by",seed(d,m)+" := by")
    for old,new in [("e.path","path"),("e.ear","outside"),("e.left","left"),("e.right","right"),
                    ("e.step","step"),("e.distinct","distinct"),("e.separate","separate"),
                    ("e.attached","attached"),("e.close","close")]:
        src=src.replace(old,new)
    return src


UNIQUE="(∀ {a b v w : V}, a ≠ b → G.Adj a v → G.Adj b v → G.Adj a w → G.Adj b w → v = w)"


def theorem_text(source,module,name):
    s=(source/(module+".lean")).read_text()
    match=re.search(rf"^theorem {name}\b",s,re.M)
    if match is None:raise ValueError((module,name))
    s=s[match.start():]
    end=re.search(r"\n(?:theorem |def |abbrev |structure |inductive |/--|end W402)",s)
    if end:s=s[:end.start()]
    return s.strip().replace("UniqueCommon G",UNIQUE)


def path_fact(d):
    # Parentheses keep each universally quantified field within one conjunction.
    return ("∃ path outside : ℕ → V, path 0 = a ∧ path "+d+" = b ∧\n"
            "      (∀ i < "+d+", G.Adj (path i) (path (i+1))) ∧\n"
            "      (∀ i ≤ "+d+", ∀ j ≤ "+d+", path i = path j → i = j) ∧\n"
            "      (∀ i ≤ "+d+", ∀ j ≤ "+d+", outside i ≠ path j) ∧\n"
            "      (∀ i ≤ "+d+", G.Adj (path i) (outside i)) ∧\n"
            "      (∀ i ≤ "+d+", ∀ j ≤ "+d+", outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)")


def path_support(source):
    order=[("DegreeGrowth","missing_neighbor"),("CycleWitness","cycle_of_ring"),("CycleWitness","square_of_four"),("CycleWitness","uniqueCommon_of_no_square"),
           ("Geodesic","geodesic_position"),("Geodesic","path_position_mem"),("Geodesic","outside_positions"),
           ("DistanceBound","adjacent_positions"),("DistanceBound","neighbor_off_geodesic"),
           ("GeodesicPlacement","walk_end_positions")]
    parts=[theorem_text(source,*p) for p in order]
    ear=theorem_text(source,"PathEars","ears_of_geodesic")
    ear=ear.replace("Nonempty (PathEars G a b p.length)",path_fact("p.length"))
    ear=ear.replace("refine ⟨⟨p.getVert","refine ⟨p.getVert").replace("?_,?_,?_,?_⟩⟩","?_,?_,?_,?_⟩")
    parts.append(ear)
    return "\n\n".join(parts)


def geometric_partition(step,d,source):
    sets={mask_of(f):f for f in choices(d)}
    groups=defaultdict(list)
    for m in sorted(sets):
        if m<=reflect(d,m):groups[m.bit_count()].append(m)
    groups=list(groups.values())
    props=[(f"The exterior neighbors form {ps[0].bit_count()} matched adjacent pairs on a shortest path of length {d}.",
            group_prop(d,ps)) for ps in groups]
    imports=["Mathlib.Combinatorics.SimpleGraph.Copy","Mathlib.Combinatorics.SimpleGraph.CycleGraph",
             "Mathlib.Combinatorics.SimpleGraph.Metric","Mathlib.Data.List.Chain","Mathlib.Data.List.Nodup",
             "Mathlib.Data.Finset.Card","Mathlib.Tactic.Push"]
    rid,out=intro_reduction(step,props,imports)
    out.extend([path_support(source),""])
    for group in groups:
        for m in group:out.extend([explicit_shape(d,sets[m]),""])
    out.extend([main_header(step,len(groups)),"  classical","  intro "+" ".join(f"case{i}" for i in range(len(groups)))+" "+BIND,
                "  by_cases square : cycleGraph 4 ⊑ G","  · exact ⟨2,by decide,square⟩",
                "  obtain ⟨walk,_,geod⟩ := conn.exists_path_of_dist a b",
                "  have config := ears_of_geodesic G (uniqueCommon_of_no_square square) walk geod floor ordinary",
                "  rw [geod,distance] at config",
                "  obtain ⟨path,outside,left,right,step,distinct,separate,attached,close⟩ := config",
                f"  let rp (i : ℕ) := path ({d}-i)",f"  let re (i : ℕ) := outside ({d}-i)",
                "  have rl : rp 0 = b := right",f"  have rr : rp {d} = a := left",
                f"  have rs (i : ℕ) (hi : i < {d}) : G.Adj (rp i) (rp (i+1)) := by",
                f"    change G.Adj (path ({d}-i)) (path ({d}-(i+1)))",f"    rw [show {d}-i = {d}-(i+1)+1 by omega]",
                f"    exact (step ({d}-(i+1)) (by omega)).symm",
                f"  have rd (i : ℕ) (hi : i ≤ {d}) (j : ℕ) (hj : j ≤ {d}) (h : rp i = rp j) : i = j := by",
                f"    have eq := distinct ({d}-i) (by omega) ({d}-j) (by omega) h","    omega",
                f"  have rsep (i : ℕ) (_ : i ≤ {d}) (j : ℕ) (_ : j ≤ {d}) : re i ≠ rp j :=",
                f"    separate ({d}-i) (by omega) ({d}-j) (by omega)",
                f"  have ra (i : ℕ) (_ : i ≤ {d}) : G.Adj (rp i) (re i) := attached ({d}-i) (by omega)",
                f"  have rc (i : ℕ) (hi : i ≤ {d}) (j : ℕ) (hj : j ≤ {d}) (h : re i = re j) : i ≤ j+1 ∧ j ≤ i+1 := by",
                f"    have eq := close ({d}-i) (by omega) ({d}-j) (by omega) h","    omega"])
    def branch(i,depth,fixed):
        pad="  "*depth
        if i<d:
            ans=[pad+f"by_cases h{i} : outside {i} = outside {i+1}"]
            for truth,jump in ((True,2),(False,1)):
                body=branch(i+jump,depth+1,(*fixed,(i,truth)))
                body[0]=pad+"· "+body[0].lstrip();ans+=body
            return ans
        m=mask_of(fixed);rev=reflect(d,m);t=min(m,rev);gi=t.bit_count()
        group=groups[gi];k=group.index(t);actual=dict(fixed)
        args=[]
        if t==m:
            points="path outside left right step distinct separate attached close"
            basic=PASS
            args=[f"h{i}" for i,_ in sets[t]]
        else:
            points="rp re rl rr rs rd rsep ra rc"
            basic=("V G b a conn ((SimpleGraph.dist_comm (G := G) (u := b) (v := a)).trans distance) "
                   "cap floor (fun z zb za => ordinary z za zb) atB atA (fun c h => near c (h.elim Or.inr Or.inl))")
            for i,truth in sets[t]:
                j=d-i-1
                if j in actual:
                    assert actual[j]==truth
                    args.append(f"h{j}.symm" if truth else f"(Ne.symm h{j})")
                else:
                    assert j>0 and actual[j-1] and not truth
                    args.append(f"(fun eq => (by have bound := (close {j-1} (by decide) {j+1} (by decide) (h{j-1}.trans eq.symm)).2; omega))")
        value="(shape"+str(t)+" "+points+" "+" ".join(args)+")"
        if len(group)>1:
            if k<len(group)-1:value="(Or.inl "+value+")"
            for _ in range(k):value="(Or.inr "+value+")"
        return [pad+f"exact case{gi} {basic}",pad+"  "+value]
    out+=branch(0,1,())
    return rid,"\n".join(out+["","end "+namespace(rid),""]),groups


def leaf(step,d,mask,source,verified):
    import gzip
    stem=f"distance{d}" if mask is None else f"distance{d}-mask{mask}"
    record=json.loads((verified/(stem+".json")).read_bytes())
    raw=gzip.decompress((verified/(stem+".lean.gz")).read_bytes())
    if hashlib.sha256(raw).hexdigest()!=record["source_sha256"]:
        raise ValueError("changed generated certificate "+stem)
    module=f"LocalDistance{d}" if mask is None else f"EarDistance{d}Mask{mask}"
    data=re.sub(r"^import \S+\n","",raw.decode(),flags=re.M).replace("W402","Erdos64BoundedCycles").strip()
    parent=step.rsplit(".H",1)[0]
    imports=["SaturatedLocal"] if mask is None else ["SaturatedLocal","EarSeed"]
    prefix=bundle(source,imports,"import OMAReductions."+qualified(parent),"")
    out=[prefix.rstrip(),"",data,"","theorem OMA.solution : "+target_of(step)+" := by"]
    if mask is None:
        out+=["  intro "+BIND,f"  exact Erdos64BoundedCycles.{module}.complete G conn distance cap floor ordinary atA atB near"]
    else:
        out+=["  intro "+BIND+" seed","  obtain ⟨xs,size,distinct,pair,edges⟩ := seed",
              f"  have placed : Erdos64BoundedCycles.EarSeed G a b {d} {mask} := ⟨xs,size,distinct,pair,edges⟩",
              f"  exact Erdos64BoundedCycles.{module}.complete G distance cap floor ordinary atA atB near placed"]
    return "\n".join(out+[""])


def build(source,verified,checkout):
    written=[]
    def save(kind,id,text,role,**extra):
        path=f"{kind}/{id}.lean"
        raw=text.encode()
        if len(raw)>512*1024:raise ValueError(f"{path} exceeds 512 KiB")
        full=checkout/path
        full.parent.mkdir(parents=True,exist_ok=True)
        full.write_bytes(raw)
        written.append({"path":path,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                        "role":role,**extra})
    for group,distances in enumerate([(2,3),(4,5),(6,7,8,9)],1):
        step=REDUCTION+f".H{group}"
        rid,src=distance_partition(step,distances)
        save("reductions",rid,src,"distance interval",distances=distances)
        for n,d in enumerate(distances,1):
            substep=rid+f".H{n}"
            if d>=6:
                save("proofs",substep,leaf(substep,d,None,source,verified),"direct certificate",distance=d)
                continue
            rid2,src,groups=geometric_partition(substep,d,source)
            save("reductions",rid2,src,"exterior neighbors on a shortest path",distance=d)
            for i,patterns in enumerate(groups,1):
                groupstep=rid2+f".H{i}"
                if len(patterns)==1:
                    pairs=[(groupstep,patterns[0])]
                else:
                    rid3,src=mask_partition(groupstep,d,patterns)
                    save("reductions",rid3,src,"matching shapes",distance=d,patterns=patterns)
                    pairs=[(rid3+f".H{j}",m) for j,m in enumerate(patterns,1)]
                for final,m in pairs:
                    save("proofs",final,leaf(final,d,m,source,verified),
                         "positive graph certificate",distance=d,pattern=m)
    if sum(r["role"] in ("positive graph certificate","direct certificate") for r in written)!=24:
        raise ValueError("incomplete graph certificate packet")
    return written


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("verified",type=Path)
    parser.add_argument("checkout",type=Path)
    parser.add_argument("manifest",type=Path)
    a=parser.parse_args()
    result=build(a.source,a.verified,a.checkout)
    a.manifest.write_text(json.dumps(result,indent=2)+"\n")
    print(len(result),"files,",sum(r["bytes"] for r in result),"bytes, maximum",max(r["bytes"] for r in result))
