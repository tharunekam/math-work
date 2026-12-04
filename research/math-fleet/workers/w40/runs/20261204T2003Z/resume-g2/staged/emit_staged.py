"""Emit small kernel inferences for shared rows of a DPLL tree. No whole-board reduction."""
import argparse
from pathlib import Path
from functools import reduce
from operator import and_

def load_tree(path):
    tokens=iter(map(int,path.read_text().split()))
    leaves=[]
    def visit(path):
        n=next(tokens)
        if n==0:
            leaves.append(path)
            return '.leaf'
        assert n>0
        return f'(.split {n-1} {visit(path+[n])} {visit(path+[-n])})'
    tree=visit([])
    assert next(tokens,None) is None
    return tree,leaves

def load_cnf(path):
    lines=path.read_text().splitlines()
    _,_,n,m=lines[0].split()
    result=[]
    for l in lines[1:]:
        vs=list(map(int,l.split()))
        assert vs.pop()==0 and 1<=len(vs)<=4
        result.append(vs)
    assert len(result)==int(m)
    return result,int(n)

def lit(x):
    return f'({abs(x)-1}, {str(x>0).lower()})'

def clause(xs):
    return '['+', '.join(map(lit,xs))+']'

def general():
    result=['''import TreeRows

namespace W40Staged
open W40Board

def AtRow (r mask : Nat) (P : Prop) := mask.testBit r = true → P

theorem join {r m n : Nat} {P : Prop} (a : AtRow r m P) (b : AtRow r n P) :
    AtRow r (m ||| n) P := by
  intro h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim a b

theorem opposite {r m : Nat} {b x : Bool} (h : AtRow r m (x = !b)) :
    AtRow r m (¬ x = b) := by
  intro hbit hx
  have both := h hbit
  cases b <;> simp_all

theorem clash {r m n : Nat} {x : Bool} (a : AtRow r m (x=false)) (b : AtRow r n (x=true)) :
    AtRow r (m &&& n) False := by
  intro h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  have h0 := a h.1
  have h1 := b h.2
  simp_all
''']
    for n in range(1,5):
        ls=' '.join(f'l{i}' for i in range(n))
        li=', '.join(f'l{i}' for i in range(n))
        prop=' ∨ '.join(f'v l{i}.1 = l{i}.2' for i in range(n))
        result.append(f'theorem row{n} {{v : Nat → Bool}} {{ {ls} : Lit }} (h : modelsClause v [{li}]) : {prop} := by')
        result+=['  obtain ⟨l, hm, he⟩ := h','  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm',
                 '  rcases hm with '+' | '.join(['rfl']*n)]
        for i in range(n):
            s='he'
            if i<n-1:s='(Or.inl he)'
            for j in range(i):s=f'(Or.inr {s})'
            result.append('  · exact '+s)
        if n==1:continue
        for i in range(n):
            others=[j for j in range(n) if j!=i]
            propnames=' '.join(f'P{j}' for j in range(n))
            masks=' '.join(f'm{j}' for j in others)
            disj=' ∨ '.join(f'P{j}' for j in range(n))
            args=' '.join(f'(a{j} : AtRow r m{j} (¬ P{j}))' for j in others)
            m=' &&& '.join(f'm{j}' for j in others)
            result.append(f'theorem step{n}_{i} {{r {masks} : Nat}} {{ {propnames} : Prop }} (cl : {disj}) {args} : AtRow r ({m}) P{i} := by')
            result.append('  intro h')
            if len(others)>1:
                result.append('  simp only [Nat.testBit_and, Bool.and_eq_true] at h')
            bits={others[-1]:'h' if len(others)==1 else 'h.2'}
            if len(others)==2:bits[others[0]]='h.1'
            if len(others)==3:
                bits[others[0]]='h.1.1';bits[others[1]]='h.1.2'
            result.append('  rcases cl with '+' | '.join(['ok']*n))
            for j in range(n):
                result.append('  · exact '+('ok' if i==j else f'(a{j} {bits[j]} ok).elim'))
    return '\n'.join(result)+'\n'

def generate(cnf,treefile):
    cs,n=load_cnf(cnf);tree,leaves=load_tree(treefile)
    u=(1<<len(leaves))-1
    seeds={}
    for r,path in enumerate(leaves):
        for l in path:seeds[l]=seeds.get(l,0)|(1<<r)
    facts={}; lines=[];deps={};active=set()
    def add(l,m,text,req):
        ix=len(lines);name=f'f{ix}'
        lines.append((name,l,m,text));deps[name]=req;facts[l]=(m,name)
        return name
    for l,m in seeds.items():
        spec=lit(l)
        j=list(seeds).index(l)
        proj='.2'*j+('.1' if j<len(seeds)-1 else '')
        add(l,m,f'(seeds v){proj}',[])
    for ix,c in enumerate(cs):
        if len(c)==1:
            l=c[0]
            add(l,u,f'(fun _ => c{ix} v hf)',[f'c{ix}'])
    for rd in range(1,128):
        old=dict(facts)
        for ix,c in enumerate(cs):
            if len(c)==1:continue
            # All unit consequences of a clause use the same snapshot.
            state=[facts.get(-l,(0,None)) for l in c]
            for i,l in enumerate(c):
                others=[s for j,s in enumerate(state) if i!=j]
                m=reduce(and_,(s[0] for s in others),u)
                om,oi=facts.get(l,(0,None))
                if (om|m)==om:continue
                refs=[s[1] for s in others]
                args=' '.join(f'(opposite ({s} v hf))' for s in refs)
                part=f'(step{len(c)}_{i} (c{ix} v hf) {args})'
                if oi:
                    part=f'(join ({oi} v hf) {part})';refs=refs+[oi]
                add(l,om|m,part,refs+[f'c{ix}'])
        closed=0;conflicts=[]
        for k in range(1,n+1):
            m,n1=facts.get(-k,(0,None));q,n2=facts.get(k,(0,None))
            if m&q&~closed:
                conflicts.append((n1,n2));closed|=m&q
        if closed==u:break
        assert old!=facts,'fixed point without refutation'
    else:raise RuntimeError('no closure')
    queue=[n for c in conflicts for n in c]
    while queue:
        x=queue.pop()
        if x not in active:
            active.add(x);queue.extend(deps.get(x,[]))
    out=[general(),f'def tree : Tree := {tree}',
         'set_option maxRecDepth 8192 in\ndef formula : List (List Lit) := [\n' +
         ',\n'.join('  '+clause(c) for c in cs)+'\n]',
         'def Sat (v : Nat → Bool) := ∀ c ∈ formula, modelsClause v c',
         'set_option maxRecDepth 8192\nset_option maxHeartbeats 3000000']
    # Prove only the columns actually used in the root tree. Checking one selected
    # leaf requires its decision path and a small integer test on each seed mask.
    seedprops = [f'AtRow (tree.row v) {m} (v {abs(l)-1} = {str(l>0).lower()})' for l,m in seeds.items()]
    proof = ['private theorem seeds (v : Nat → Bool) : '+' ∧ '.join(seedprops)+' := by']
    def seed_cases(group,path,indent):
        if len(group)==1 and len(leaves[group[0]])==len(path):
            r=group[0]
            steps=', '.join(f'e{j}' for j in range(len(path)))
            proof.append(indent+f'have hrow : tree.row v = {r} := by simp [tree, Tree.row, Tree.count, {steps}]')
            proof.append(indent+'rw [hrow]')
            pieces=[]
            for l,m in seeds.items():
                if l in path:pieces.append('(fun _ => rfl)')
                else:pieces.append(f'(fun h => ((by decide : ¬ ({m}:Nat).testBit {r} = true) h).elim)')
            proof.append(indent+'exact ⟨'+', '.join(pieces)+'⟩')
            return
        k=abs(leaves[group[0]][len(path)])
        proof.append(indent+f'cases e{len(path)} : v {k-1} with')
        for b,arm in [(-1,'false'),(1,'true')]:
            proof.append(indent+'| '+arm+' =>')
            sub=[r for r in group if leaves[r][len(path)]==b*k]
            seed_cases(sub,path+[b*k],indent+'  ')
    seed_cases(list(range(len(leaves))),[],'  ')
    out.append('\n'.join(proof))
    for i,c in enumerate(cs):
        if f'c{i}' not in active:continue
        prop=' ∨ '.join(f'v {abs(l)-1} = {str(l>0).lower()}' for l in c)
        out.append(f'private theorem c{i} (v : Nat → Bool) (hf : Sat v) : {prop} :=\n  row{len(c)} (hf {clause(c)} (by decide +kernel))')
    for name,l,m,body in lines:
        if name not in active:continue
        binder='_hf' if body.startswith('(seeds v)') else 'hf'
        out.append(f'private theorem {name} (v : Nat → Bool) ({binder} : Sat v) : AtRow (tree.row v) {m} (v {abs(l)-1} = {str(l>0).lower()}) :=\n  {body}')
    final=None
    for a,b in conflicts:
        part=f'(clash ({a} v hf) ({b} v hf))'
        final=part if final is None else f'(join {final} {part})'
    out.append('theorem refuted (v : Nat → Bool) (hf : Sat v) : False := by\n'+
               f'  have bad : AtRow (tree.row v) {u} False := {final}\n'+
               '  apply bad\n  have h := tree.row_lt v\n  have hb : (2^tree.count-1).testBit (tree.row v) = true := by simpa using h\n  exact hb\nend W40Staged\n#print axioms W40Staged.refuted\n')
    return '\n\n'.join(out),{'rows':len(leaves),'clauses':len(cs),'usedClauses':len([s for s in active if s.startswith('c')]),'usedFacts':len([s for s in active if s.startswith('f')]),'rounds':rd,'conflictColumns':len(conflicts)}

if __name__=='__main__':
    import json
    p=argparse.ArgumentParser()
    for a in ('cnf','tree','out'):p.add_argument(a,type=Path)
    a=p.parse_args();src,summary=generate(a.cnf,a.tree);a.out.write_text(src);print(json.dumps(summary))
