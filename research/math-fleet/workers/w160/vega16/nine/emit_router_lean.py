"""Render the frozen router as signed integer identities, sparse Farkas lemmas and a Lean case tree."""
from fractions import Fraction
from math import lcm
from pathlib import Path
import json
from replay_router import check

ROOT = Path(__file__).parent
def pack(row):
    assert len(row)==9 and all(-32 <= x < 32 for x in row)
    return sum((32+x) << (6*i) for i,x in enumerate(row))
def ar(xs):
    return '#['+', '.join(map(str,xs))+']'
def ls(xs):
    return '['+', '.join(map(str,xs))+']'
def start():
    return ['import Mathlib','','namespace W160NineRouting',
            'open scoped BigOperators','open W160NineMeaning W160LinearMeaning W160AllCells','']
def render():
    path=ROOT/'router-certificate.json'
    check(path)
    d=json.loads(path.read_text())
    vertices=d['vertices_deci_thirds']
    base=[tuple(x) for x in d['base']]
    signed=[tuple(x) for x in d['forms']]
    facets=[[tuple(x) for x in z] for z in d['barycentric_halfspaces']]
    def neg(row):return tuple(-x for x in row)
    def facts(row):return f'0 ≤ eval {pack(row)} w'
    matrices=start()+['def Sparse (w : V → ℝ) : Prop := ∃ t : V → ℝ,',
        '  (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧ (∑ x, t x) = 1/2 ∧ W160Interpolation.edge rel t t ≤ 1/25','',
        'def Pos (rows : List ℕ) (w : V → ℝ) : Prop := ∀ r ∈ rows, 0 ≤ eval r w','',
        'theorem extend {rows : List ℕ} {k : ℕ} {w : V → ℝ} (h : Pos rows w) (hk : 0 ≤ eval k w) :',
        '    Pos (k::rows) w := by','  intro r hr','  rcases List.mem_cons.mp hr with hr | hr',
        '  · simpa only [hr] using hk','  · exact h r hr','']
    for sid,(s,rs) in enumerate(zip(d['simplices'],facets)):
        ds=[sum(v*z for v,z in zip(vertices[a],r)) for a,r in zip(s,rs)]
        assert min(ds)>0
        factors=[Fraction(30,k) for k in ds]
        den=lcm(*(x.denominator for x in factors))
        mult=[int(x*den) for x in factors]
        cap=[[16*k for k in vertices[i]] for i in s]
        assert all(sum(cap[i][x]*mult[i]*rs[i][y] for i in range(9)) ==
                   (480*den if x==y else 0) for x in range(9) for y in range(9))
        matrices.extend([f'def rows_{sid} : Array ℕ := '+ar(map(pack,rs)),
            f'def mult_{sid} : Array ℕ := '+ar(mult),
            'set_option maxRecDepth 16000 in','set_option maxHeartbeats 4000000 in',
            f'theorem inverse_{sid} : matrixOK simplex_{sid} rows_{sid} mult_{sid} {den} = true := by decide +kernel',
            f'theorem region_{sid} (w : V → ℝ) (hm : (∑ x, w x) = 1)'])
        matrices.extend(f'    (a{i} : {facts(r)})' for i,r in enumerate(rs))
        matrices += ['    : Sparse w := by',
            f'  apply good_root_{sid} w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_{sid} hm ?_)',
            '  intro i','  fin_cases i <;> first '+' '.join(f'| exact a{j}' for j in range(9)),'']
    matrices.extend(['end W160NineRouting',''])
    # A dual coefficient list is shared whenever the same mathematical implication recurs.
    dual_ids={}
    duals=start()
    def dual(den,row,terms):
        if len(terms)==1 and terms[0] == (den,row):
            return None
        key=(den,row,tuple(terms))
        if key not in dual_ids:
            n=len(dual_ids);dual_ids[key]=n
            duals.append(f'theorem dual_{n} (w : V → ℝ)')
            duals.extend(f'    (h{i} : {facts(s)})' for i,(k,s) in enumerate(terms))
            duals.append(f'    : {facts(row)} := by')
            data=ls(f'({k}, {pack(r)})' for k,r in terms)
            duals.append(f'  apply implication {den} {pack(row)} {data} w (by decide +kernel)')
            duals.extend(['  intro p hp','  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp',
                '  rcases hp with '+' | '.join('rfl' for _ in terms)+' <;> assumption',''])
        return dual_ids[key]
    for leaf in d['leaves']:
        avail=base+[signed[k] if sign==1 else neg(signed[k]) for k,sign in leaf['trail']]
        for row,combo in zip(facets[leaf['simplex']],leaf['duals']):
            den=lcm(*(q for i,p,q in combo))
            dual(den,row,sorted((p*(den//q),avail[i]) for i,p,q in combo))
    duals.extend(['end W160NineRouting',''])
    contexts=start()+['def baseRows : List ℕ := '+ls(map(pack,base)),'']
    def symbol(k):return 'node_'+str(k) if k>=0 else 'leaf_'+str(-k-1)
    def context(k):return 'ctx_'+symbol(k)
    contexts.append('abbrev '+context(d['root'])+' := baseRows')
    def add_context(k):
        if k<0:return
        f,y,n=d['nodes'][k]
        for child,row in [(y,signed[f]),(n,neg(signed[f]))]:
            contexts.append(f'def {context(child)} : List ℕ := {pack(row)} :: {context(k)}')
            add_context(child)
    add_context(d['root'])
    contexts.extend(['','end W160NineRouting',''])
    leafs=start()
    for leaf_id,leaf in enumerate(d['leaves']):
        ctx=context(-leaf_id-1)
        avail=base+[signed[k] if sign==1 else neg(signed[k]) for k,sign in leaf['trail']]
        used=sorted(set(i for du in leaf['duals'] for i,p,q in du))
        leafs.extend([f'theorem solve_leaf_{leaf_id} (w : V → ℝ) (hm : (∑ x, w x) = 1)',
            f'    (h : Pos {ctx} w) : Sparse w := by'])
        for i in used: leafs.append(f'  have h{i} := h {pack(avail[i])} (by decide +kernel)')
        parts=[]
        for row,combo in zip(facets[leaf['simplex']],leaf['duals']):
            den=lcm(*(q for i,p,q in combo))
            seq=sorted((p*(den//q),avail[i],i) for i,p,q in combo)
            nd=dual(den,row,[(a,b) for a,b,_ in seq])
            args=' '.join(f'h{i}' for _,_,i in seq)
            parts.append(args if nd is None else f'(dual_{nd} w {args})')
        leafs.extend([f'  exact region_{leaf["simplex"]} w hm '+' '.join(parts),''])
    leafs.extend(['end W160NineRouting',''])
    nodes=start()
    def inner(k):
        if k<0:return
        f,y,n=d['nodes'][k];inner(y);inner(n)
        rw=signed[f];negw=neg(rw)
        nodes.extend([f'theorem solve_node_{k} (w : V → ℝ) (hm : (∑ x, w x) = 1)',
            f'    (h : Pos {context(k)} w) : Sparse w := by',
            f'  by_cases hp : {facts(rw)}',f'  · exact solve_{symbol(y)} w hm (extend h hp)',
            f'  · have hn : {facts(negw)} := by',f'      rw [opposite {pack(rw)} {pack(negw)} w (by decide +kernel)]',
            '      exact neg_nonneg.mpr (le_of_not_ge hp)',f'    exact solve_{symbol(n)} w hm (extend h hn)',''])
    inner(d['root'])
    nodes.extend(['theorem sparse_of_base (w : V → ℝ) (hm : (∑ x, w x) = 1) (h : Pos baseRows w) :',
        '    Sparse w := solve_node_0 w hm h','','end W160NineRouting',''])
    return {k:'\n'.join(v) for k,v in [('RouterMatrices',matrices),('RouterDuals',duals),
            ('RouterContexts',contexts),('RouterLeaves',leafs),('RouterNodes',nodes)]}
if __name__=='__main__':
    for name,text in render().items():(ROOT/(name+'.lean')).write_text(text)
