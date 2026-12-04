"""Group sibling subtrees into one kernel obligation per bounded forest.

All data are taken from the independently replayed pure-linear full trees.
This generator emits ordinary Lean declarations, not a mathematical verdict.
Neither ordering nor missing children can be accepted: branch evidence checks
the exact ordered successor list, and each forest covers its full initial list.
"""
from pathlib import Path
import json,hashlib,gzip,sys
from generate_linear_plan import LinearTree,ROOTS

HERE=Path(__file__).resolve().parent
HEADER='''import Mathlib
namespace FleetCertificate.ForestChunks
open W20CompositeOracle
private def Safe (s : State) : Prop := ¬ Counterexample s
private def Every (xs : List State) : Prop := ∀ s ∈ xs, Safe s
private theorem singleton {s : State} (h : Safe s) : Every [s] := by
  intro t ht
  have e : t = s := by simpa only [List.mem_singleton] using ht
  subst t; exact h
private theorem join {xs ys : List State} (a : Every xs) (b : Every ys) :
    Every (xs ++ ys) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact a s h
  · exact b s h
private def B := children isComposite
private def L := leafOKLinearDirect isComposite
private theorem sm : smallPureCheck isComposite = true := by decide +kernel
private theorem block (ops : List ℕ) (xs : List State)
    (h : checkPlan L L B ops xs = true) : Every xs :=
  checkPlan_sound Counterexample L L B
    (leafOKLinearDirect_sound isComposite (@isComposite_sound) sm)
    (leafOKLinearDirect_sound isComposite (@isComposite_sound) sm)
    (children_sound isComposite (@isComposite_sound)) ops xs h
private theorem split (s : State) {xs : List State} (h : Every xs)
    (v : B s = some xs) : Safe s := by
  intro bad
  obtain ⟨t,ht,next⟩ := children_sound isComposite (@isComposite_sound) s xs v bad
  exact h t ht next
'''
def emit(trees,limit):
    lines=[HEADER,''];stats=[]; option='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in'
    root_tags = {'no281': 'a', 'with281': 'b'}
    if len({tree.label for tree in trees}) != len(trees):
        raise ValueError('Each root may occur only once')
    for tree in trees:
        tag = root_tags[tree.label]
        names={};decls=[];body=[];groups=[];branches=[]
        def sn(i):
            if i not in names:
                n=tag+str(len(names));names[i]=n
                ps,v,l=tree.states[i]
                val=('no383Initial' if tag=='a' else 'with281Initial') if not i else f'⟨[{",".join(map(str,ps))}],{v},{l}⟩'
                decls.append(f'private def {n} : State := {val}')
            return names[i]
        def group(kids):
            assert kids
            ops=b''.join(tree.code[i:tree.tails[i]] for i in kids);assert len(ops)<=limit
            name='g'+tag+str(len(groups));groups.append(len(ops))
            xs='['+','.join(sn(i) for i in kids)+']'
            # Using inline lists keeps every initial forest manifest in the
            # proof; block itself is independent of how these bytes were made.
            code='['+','.join(map(str,ops))+']'
            body.extend([option,f'private theorem {name} : Every {xs} := block {code} _ (by decide +kernel)'])
            return name
        def node(i):
            s=sn(i);name='h'+s;kids=tree.kids[i];pending=[];cost=0;pieces=[]
            def flush():
                nonlocal pending,cost
                if pending:pieces.append(group(pending));pending=[];cost=0
            for j in kids:
                size=tree.tails[j]-j
                if size>limit:
                    flush();pieces.append('(singleton '+node(j)+')')
                else:
                    if cost+size>limit:flush()
                    pending.append(j);cost+=size
            flush()
            assert pieces
            folded=pieces[-1]
            for term in reversed(pieces[:-1]):folded='(join '+term+' '+folded+')'
            body.extend([option,f'private theorem {name} : Safe {s} := split {s} {folded} (by decide +kernel)'])
            branches.append(i);return name
        result=node(0)
        lines.extend(decls+body+[f'theorem {"no383" if tag=="a" else "with281"}_initial_absent : ¬ Counterexample {sn(0)} := {result}',''])
        stats.append(dict(root=tree.label,states=len(names),forest_obligations=len(groups),
                          branch_obligations=len(branches),maximum_forest=max(groups),
                          covered_nodes=sum(groups)+len(branches)))
        assert sum(groups)+len(branches)==len(tree.code)
    lines+=['end FleetCertificate.ForestChunks','']
    data='\n'.join(lines).encode()
    return data,dict(limit=limit,source_bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),roots=stats)
if __name__=='__main__':
    d=HERE/'forest-chunks';d.mkdir(exist_ok=True);trees=[LinearTree(n) for n in ROOTS];rows=[]
    for k in [64,96,128,192,256,384,512,768,1024]:
        source,r=emit(trees,k);rows.append(r)
        if k in (128,256,512,1024):(d/f'Forest{k}.lean.gz').write_bytes(gzip.compress(source,mtime=0))
        print(json.dumps(r),flush=True)
    (d/'variants.json').write_text(json.dumps(rows,indent=2)+'\n')
