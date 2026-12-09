"""Emit ordinary Mathlib proofs of the two real weighted sparse-half theorems.

The seven rational leaves are hints. The generated proofs use ordered field
arithmetic, and each permutation, capacity claim and energy identity is
checked by Lean. All graph and theorem definitions are in ApexDefs.lean.
"""
import json
import re
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

packets, out = map(Path, sys.argv[1:])
out.mkdir(exist_ok=True)
N = 14
V = range(N)
E = [(x,y) for x in range(8) for y in range(x+1,8) if 3 <= y-x <= 5]
E += [(x,y) for x in range(8) for y in ((8,11) if x<3 else (9,12) if x<6 else (10,13))]
E += [(8+i,8+(i+1)%6) for i in range(6)]
E = sorted(tuple(sorted(e)) for e in E)
assert len(E) == len(set(E)) == 34

def bits(m):
    return [i for i in V if m >> i & 1]

def independent(m):
    return all(not (m>>i & m>>j & 1) for i,j in E)

masks = [m for m in range(1<<N) if independent(m) and
         all(not independent(m|1<<i) for i in V if not m>>i&1)]
coords = [tuple(F(i==j) for j in V) for i in V]
ones = tuple(F(1) for i in V)
zero = tuple(F(0) for i in V)
half = F(1,2)
cfg = {'Nine': ('9-25',F(9,25),F(27,800)), 'Three': ('3-8',F(3,8),F(5,128))}

def num(q):
    q=F(q)
    if q.denominator==1:
        return str(q.numerator) if q>=0 else f'({q.numerator})'
    return f'({q.numerator} / {q.denominator})'

def plus(parts):
    return ' + '.join(parts) or '0'

def w(i):
    return f'w {i}'

def form(row):
    base = Counter(row).most_common(1)[0][0]
    terms = ([(base, 'mass w')] if base else [])
    terms += [(c-base,w(i)) for i,c in enumerate(row) if c!=base]
    s = ''
    for c,e in terms:
        val=e if abs(c)==1 else num(abs(c))+' * '+e
        s += ((' - ' if c<0 else ' + ') if s else ('-' if c<0 else ''))+val
    return '('+(s or '0')+')'

def masked(m):
    return tuple(F((m>>i)&1) for i in V)

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def negative(row):
    return tuple(-x for x in row)

def constant(q):
    return tuple(F(q) for i in V)

def forms(alpha):
    rows = coords + [sub(constant(alpha),masked(m)) for m in masks]
    return rows + [sub(masked(255),constant(half))] + [sub(coords[8],coords[j]) for j in (9,11,12)]

def balance(items, combine):
    if len(items)==1:
        return items[0]
    k=len(items)//2
    return combine(balance(items[:k],combine),balance(items[k:],combine))

def poly(f,g):
    return {(i,j): f[i]*g[j] + (f[j]*g[i] if i!=j else 0) for i in V for j in range(i,N)}

def write(name, imports, body):
    header='\n'.join('import '+m for m in imports)
    source=header+'\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace ApexDeleted\n\n'
    (out/(name+'.lean')).write_text(source+'\n'.join(body)+'\n\nend ApexDeleted\n')

def vec(entries):
    return '!['+', '.join(entries)+']'

def cost(entries, omit_zero=False):
    terms=[f'({entries[i]}) * ({entries[j]})' for i,j in E
           if not omit_zero or '0' not in (entries[i],entries[j])]
    return '(2 * ('+plus(terms)+'))'

write('ApexDefs', [
    'Mathlib.Data.Real.Basic', 'Mathlib.Data.Fin.VecNotation', 'Mathlib.Data.Fintype.Basic',
    'Mathlib.Tactic.Linarith', 'Mathlib.Tactic.Ring',
    'Mathlib.Tactic.FinCases', 'Mathlib.Tactic.NormNum',
], [
    'abbrev Weights := Fin 14 → ℝ',
    'def mass (w : Weights) : ℝ := '+plus(map(w,V)),
    'def orderedEnergy (w : Weights) : ℝ := '+cost(list(map(w,V))),
    'def Independent (s : List (Fin 14)) : Prop := s.Nodup ∧ '+
        ' ∧ '.join(f'({i} ∉ s ∨ {j} ∉ s)' for i,j in E),
    'set_option synthInstance.maxSize 4096 in',
    'instance (s : List (Fin 14)) : Decidable (Independent s) := by unfold Independent; infer_instance',
    'def alphaAtMost (w : Weights) (a : ℝ) : Prop := ∀ s : List (Fin 14), Independent s → (s.map w).sum ≤ a',
    'def coreMass (w : Weights) : ℝ := '+plus(map(w,range(8))),
    'def Cheap (w : Weights) (b : ℝ) : Prop := ∃ x : Weights, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ mass x = 1/2 ∧ orderedEnergy x ≤ b',
])

def bind(rows):
    return [f'    (h{i} : 0 ≤ {form(row)})' for i,row in enumerate(rows)]

def leaf(name, rows, proof, bound):
    products, actions = proof
    outln=[f'theorem leaf{name} (w : Weights) (hm : mass w = 1)', *bind(rows),
           f'    : Cheap w {num(bound)} := by', '  by_contra bad']
    P = poly(ones,ones)
    residual = {k:bound*v for k,v in P.items()}
    positive=[]
    def term(i,j,q):
        a,b=form(rows[i]),form(rows[j])
        val=f'({num(q)} * {a} * {b})'
        pr=f'(mul_nonneg (mul_nonneg (by norm_num) h{i}) h{j})'
        positive.append((val,pr))

    for i,j,q in products:
        q=F(q)
        assert q>=0
        if q:
            term(i,j,q)
            for k,v in poly(rows[i],rows[j]).items():
                residual[k]-=q*v
    energies=[]
    assert sum(F(act[2]) for act in actions)==1
    for n,(m,p,q,l,u) in enumerate(actions):
        q=F(q)
        assert q>0 and p not in bits(m)
        pivot=sub(constant(half),masked(m))
        entries=[w(i) if i in bits(m) else '0' for i in V]
        entries[p]=form(pivot)
        vectors=[coords[i] if i in bits(m) else zero for i in V]
        vectors[p]=pivot
        for i,j in E:
            for k,v in poly(vectors[i],vectors[j]).items():
                residual[k]-=2*q*v
        energy=cost(entries,True)
        energies.append(f'{num(q)} * {energy}')
        for cert,goal,side in [(l,'0 ≤ '+form(pivot),'lo'),(u,form(pivot)+' ≤ '+w(p),'hi')]:
            used = list(range(N)) + [N+i-1 for i,_ in cert if i]
            used = list(dict.fromkeys(used))
            facts=', '.join('h'+str(i) for i in used)
            expand_at = ' '.join(['hm', *[f'h{i}' for i in used if 'mass w' in form(rows[i])], '⊢'])
            outln += [f'  have {side}{n} : {goal} := by',
                      f'    simp only [mass] at {expand_at}',
                      f'    linarith only [hm, {facts}]']
        outln += [f'  have bad{n} : {num(bound)} * (mass w)^2 < {energy} := by',
                  '    apply lt_of_not_ge','    intro hc','    apply bad',
                  f'    refine ⟨{vec(entries)}, ?_, ?_, ?_⟩',
                  '    · intro i','      fin_cases i']
        for i in V:
            if i==p:
                cap=f'⟨lo{n}, hi{n}⟩'
            elif i in bits(m):
                cap=f'⟨h{i}, le_rfl⟩'
            else:
                cap=f'⟨le_rfl, h{i}⟩'
            outln.append('      · exact '+cap)
        # The only fractional coordinate fills the remaining mass.
        outln += ['    · change '+plus(entries)+' = 1/2',
                  '      simp only [mass] at hm ⊢','      linarith only [hm]',
                  '    · calc',f'        _ = {energy} := by',
                  '          change '+cost(entries)+' = _','          ring',
                  f'        _ ≤ {num(bound)} := by simpa only [hm, one_pow, mul_one] using hc']
    for (i,j),q in residual.items():
        assert q>=0, (name,i,j,q)
        if q:
            term(i,j,q)
    # A balanced sum keeps the elaborator's recursion depth small.
    expr=balance([a for a,b in positive],lambda x,y:f'({x} + {y})')
    pos=balance([b for a,b in positive],lambda x,y:f'(add_nonneg {x} {y})')
    lhs=f'{num(bound)} * (mass w)^2 - ('+plus(energies)+')'
    outln += ['  have hbound : 0 ≤ '+lhs+' := by','    calc',
              '      (0 : ℝ) ≤ '+expr+' := by exact '+pos,
              '      _ = '+lhs+' := by simp only [mass]; ring',
              '  linarith only [hbound, '+', '.join('bad'+str(n) for n in range(len(actions)))+']']
    # Keep a uniform argument list for the decision tree. Each certificate
    # uses a subset of the inequalities, so identify its unused binders.
    used = set(re.findall(r'\bh\d+\b', '\n'.join(outln[len(rows) + 1:])))
    for i in range(len(rows)):
        if f'h{i}' not in used:
            outln[i + 1] = outln[i + 1].replace(f'(h{i} :', f'(_h{i} :')
    write('Apex'+name,['ApexDefs'],outln)

def order(name, packet, alpha, bound):
    imports=[]
    def walk(node, rows, suffix, pad):
        if node[0]=='r':
            leaf(name+suffix,rows,node[1],bound)
            imports.append('Apex'+name+suffix)
            return [pad+'exact leaf'+name+suffix+' w hm '+' '.join('h'+str(i) for i in range(len(rows)))]
        _,v,t,a,b=node
        row=sub(tuple(map(F,v)),constant(F(t)))
        i=len(rows)
        return [pad+f'by_cases h{i} : 0 ≤ {form(row)}',pad+'·']+walk(a,rows+[row],suffix+'L',pad+'  ')+[
            pad+'·',pad+f'  have hn : 0 ≤ {form(negative(row))} := by linarith only [h{i}]',
            pad+f'  clear h{i}',pad+f'  have h{i} := hn']+walk(b,rows+[negative(row)],suffix+'R',pad+'  ')
    base=forms(alpha)
    code=[f'theorem ordered{name} (w : Weights) (hm : mass w = 1)',*bind(base),f'    : Cheap w {num(bound)} := by']
    code+=walk(packet['tree'],base,'','  ')
    write('Apex'+name+'Ordered',imports,code)

def reindex(p,row):
    """Normal form evaluated on the permuted vector v, retaining mass v."""
    return re.sub(r'w (\d+)',lambda m:w(p[int(m.group(1))]),form(row).replace('mass w','mass v'))

def orbit_maps():
    for flip in (False,True):
        for shift in (0,3):
            p=[(5-i)%8 if flip else i for i in range(8)]
            p += [8+(((1-i) if flip else i)+shift)%6 for i in range(6)]
            assert sorted(p)==list(V)
            assert {tuple(sorted((p[i],p[j]))) for i,j in E}==set(E)
            yield p

def theorem(name, alpha, bound):
    pre=[f'    (w : Weights) (hw : ∀ i, 0 ≤ w i) (hm : mass w = 1)',
         f'    (hc : 1/2 ≤ coreMass w) (hi : alphaAtMost w {num(alpha)})']
    body=[]
    maps=list(orbit_maps())
    for p in maps:
        s=p[8]
        body += [f'private theorem orient{name}At{s}',*pre,
                 *[f'    (o{k} : w {p[k]} ≤ w {s})' for k in (9,11,12)],
                 f'    : Cheap w {num(bound)} := by',
                 '  let v : Weights := '+vec([w(j) for j in p]),
                 '  have hv : mass v = 1 := by',
                 '    change '+plus(w(j) for j in p)+' = 1',
                 '    unfold mass at hm','    linarith only [hm]',
                 f'  have hs : Cheap v {num(bound)} := by',
                 f'    apply ordered{name} v hv']
        for i in V:
            body.append(f'    · exact hw {p[i]}')
        base=forms(alpha)
        for n,m in enumerate(masks):
            inds=', '.join(str(p[j]) for j in bits(m))
            body += [f'    · have h := hi ([{inds}] : List (Fin 14)) (by decide)',
                     '      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h',
                     '      change 0 ≤ '+reindex(p,base[N+n]),
                     '      rw [hv]','      linarith only [h]']
        body += ['    · change 0 ≤ '+reindex(p,base[-4]),
                 '      rw [hv]','      unfold coreMass at hc','      unfold mass at hm',
                 '      linarith only [hm,hc]']
        for k,row in zip((9,11,12),base[-3:]):
            body+=['    · change 0 ≤ '+reindex(p,row),f'      linarith only [o{k}]']
        inv=[p.index(i) for i in V]
        vals=[f'x {i}' for i in inv]
        body+=['  obtain ⟨x, hx, hmass, hcost⟩ := hs',f'  refine ⟨{vec(vals)}, ?_, ?_, ?_⟩',
               '  · intro i','    fin_cases i']+[f'    · exact hx {inv[i]}' for i in V]
        body+=['  · change '+plus(vals)+' = 1/2','    unfold mass at hmass','    linarith only [hmass]',
               '  · calc','      _ = orderedEnergy x := by',
               '        change '+cost(vals)+' = '+cost([f'x {i}' for i in V]),
               '        ring','      _ ≤ _ := hcost','']
    body += [f'theorem sparseHalf{name}',*pre,f'    : Cheap w {num(bound)} := by']
    choices=[8,9,11,12]
    def tournament(current, stage, pad):
        if stage==4:
            body.append(pad+f'apply orient{name}At{current} w hw hm hc hi')
            body.append(pad+'all_goals linarith only [d1,d2,d3]')
            return
        nxt=choices[stage]
        body.append(pad+f'rcases le_total (w {current}) (w {nxt}) with d{stage} | d{stage}')
        for winner in [nxt,current]:
            body.append(pad+'·')
            tournament(winner,stage+1,pad+'  ')
    tournament(choices[0],1,'  ')
    write('Apex'+name,['Apex'+name+'Ordered'],body)

for name,(file,alpha,bound) in cfg.items():
    packet = json.loads((packets/('certificate-'+file+'.json')).read_text())
    assert F(packet['alpha'])==alpha and packet['orientation']==[[8,j] for j in (9,11,12)]
    order(name,packet,alpha,bound)
    theorem(name,alpha,bound)
write('ApexChecked',['ApexNine','ApexThree'],
      ['#check sparseHalfNine','#check sparseHalfThree','#print axioms sparseHalfNine','#print axioms sparseHalfThree'])
