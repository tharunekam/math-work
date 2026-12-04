"""Generate a kernel-checkable conditional Vega13 certificate leaf.

The numerical solver is never trusted: an independent Python verifier checks
the input, then Lean `ring` checks the integer-cleared polynomial identity.
This first implementation deliberately emits readable proof terms.
"""
from pathlib import Path
from fractions import Fraction
import json
import math
import sys
import importlib.util

ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('model',ROOT/'model.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)

def scalar(x):
    x=Fraction(x)
    if x.denominator==1:return str(x.numerator) if x>=0 else f'({x.numerator})'
    return f'({x.numerator} / {x.denominator} : ℝ)'

def linear(cs,vs):
    ts=[]
    for c,v in zip(cs,vs):
        c=Fraction(c)
        if c:
            ts.append(v if c==1 else f'{scalar(c)} * {v}')
    return '('+' + '.join(ts)+')' if ts else '(0 : ℝ)'

def quadratic(cs,vs):
    ts=[]
    for c,(i,j) in zip(cs,m.MONOMIALS):
        if c:ts.append(f'{scalar(c)} * {vs[i]} * {vs[j]}')
    return '('+' + '.join(ts)+')' if ts else '(0 : ℝ)'

def margin(e,vs):
    S=linear([1]*13,vs);F=linear(m.mask_vector(e['mask']),vs)
    N=linear(m.mask_vector(e['mask']&m.NEIGHBOR_MASKS[e['partial']]),vs)
    Q=quadratic(m.quadratic(e['mask']),vs)
    return f'({S} ^ 2 - 25 * ({Q} + ({S} - 2 * {F}) * {N}))'

def chain(op,terms):
    result=terms[0]
    for t in terms[1:]:result=f'{op} ({result}) ({t})'
    return result

def generate(source,destination,name):
    d=json.loads(source.read_text());assert d['status']=='exact'
    active=[e for e in d['endpoints'] if Fraction(e['alpha'])>0]
    assert sum(Fraction(e['alpha']) for e in active)==1
    terms=d['nonnegative_terms'];forms=d['forms']
    allq=[Fraction(e['alpha']) for e in active]+[Fraction(t['multiplier']) for t in terms]
    assert all(x>=0 for x in allq)
    D=math.lcm(*(x.denominator for x in allq))
    a=[int(Fraction(e['alpha'])*D) for e in active]
    b=[int(Fraction(t['multiplier'])*D) for t in terms]
    # Independently re-check exactly the coefficient equality emitted below.
    lhs=[sum(k*m.endpoint_margin(e['mask'],e['partial'])[j] for k,e in zip(a,active)) for j in range(91)]
    rhs=[sum(k*Fraction(t['coefficients'][j]) for k,t in zip(b,terms)) for j in range(91)]
    assert lhs==rhs
    vs=[f'x{i}' for i in range(13)]
    f=[linear(q['coefficients'],vs) for q in forms]
    ps=[margin(e,vs) for e in active]
    gs=[];proofs=[]
    for t in terms:
        if t['kind']=='linear_product':
            i,j=t['indices'];gs.append(f'({f[i]} * {f[j]})');proofs.append(f'mul_nonneg h{i} h{j}')
        elif t['kind']=='square':
            v=linear(t['linear_coefficients'],vs);gs.append(f'({v} ^ 2)');proofs.append(f'sq_nonneg {v}')
        elif t['kind']=='density':
            gs.append(quadratic(m.DENSE_POLYNOMIAL,vs));proofs.append('hdense')
        else:raise ValueError(t['kind'])
    left=' + '.join(f'{k} * {p}' for k,p in zip(a,ps))
    right=' + '.join(f'{k} * {g}' for k,g in zip(b,gs))
    used=set(i for t in terms if t['kind']=='linear_product' for i in t['indices'])
    lines=['import EndpointMixtures','',f'/-! Generated from {source.name}. Conditional regional proof only. -/',
           'set_option maxRecDepth 100000','set_option maxHeartbeats 0','',
           'namespace W22Vega13.Generated','',f'theorem {name}_polynomial',
           '    ('+' '.join(vs)+' : ℝ)']
    lines += [f'    ({"h" if i in used else "_h"}{i} : 0 ≤ {form})' for i,form in enumerate(f)]
    if any(t['kind']=='density' for t in terms):lines += [f'    (hdense : 0 ≤ {quadratic(m.DENSE_POLYNOMIAL,vs)})']
    lines += ['    : '+' ∨ '.join(f'0 ≤ {p}' for p in ps)+' := by']
    for i,(g,p) in enumerate(zip(gs,proofs)):lines += [f'  have g{i} : 0 ≤ {g} := {p}']
    nonneg=[f'mul_nonneg (show (0 : ℝ) ≤ {k} by norm_num) g{i}' for i,k in enumerate(b)]
    lines += [f'  have hnonneg : 0 ≤ {right} :=',f'    {chain("add_nonneg",nonneg)}',
              f'  have identity : {left} = {right} := by ring',
              f'  have hmix : 0 ≤ {left} := by rw [identity]; exact hnonneg',
              '  by_contra hn','  push Not at hn',
              '  rcases hn with ⟨'+', '.join(f'hn{i}' for i in range(len(ps)))+'⟩']
    neg=[f'mul_neg_of_pos_of_neg (show (0 : ℝ) < {k} by norm_num) hn{i}' for i,k in enumerate(a)]
    lines += [f'  have hnegative : {left} < 0 :=',f'    {chain("add_neg",neg)}',
              '  exact (not_lt_of_ge hmix) hnegative','',f'#print axioms {name}_polynomial',
              '']
    if not any(t['kind']=='density' for t in terms):
        atoms=[f'(w (p {i}))' for i in range(5)]+[f'(w (t {i}))' for i in range(8)]
        fw=[linear(q['coefficients'],atoms) for q in forms]
        lines += [f'theorem {name}_sparse_half (w : Vertex → ℝ) (hw : Admissible w)']
        lines += [f'    (h{i} : 0 ≤ {fw[i]})' for i in range(38,len(forms))]
        lines += ['    : SparseHalf w := by']
        for i in range(13):
            v=f'p {i}' if i<5 else f't {i-5}'
            lines += [f'  have h{i} : 0 ≤ {fw[i]} := hw.nonneg ({v})']
        for i in range(13,34):
            lines += [f'  have h{i} : 0 ≤ {fw[i]} := by',
                      f'    have h := le_of_lt (independent_form_pos w hw.mass hw.independent ({i-13} : Fin 21))',
                      '    convert h using 1 <;> norm_num [sum_weights, independentSet, p, t, Fin.sum_univ_succ, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> ring']
        for i,field in [(34,'sym10'),(35,'sym30'),(36,'sym43')]:
            lines += [f'  have h{i} : 0 ≤ {fw[i]} := by linarith only [hw.{field}]']
        lines += [f'  have h37 : 0 ≤ {fw[37]} := by',
                  '    have h := le_of_lt (pentagon_form_pos w hw.mass hw.pentagon)',
                  '    convert h using 1 <;> norm_num [sum_weights, Fin.sum_univ_succ, p, t, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> ring',
                  f'  have hcases := {name}_polynomial '+ ' '.join(atoms)+' '+ ' '.join(f'h{i}' for i in range(len(forms))),
                  '  rcases hcases with '+' | '.join('hmargin' for _ in active)]
        cindex={tuple(q['coefficients']):i for i,q in enumerate(forms)}
        for e in active:
            mask=e['mask'];partial=e['partial'];vertices=[(f'p {i}' if i<5 else f't {i-5}') for i in range(13) if mask>>i&1]
            F='{'+', '.join(vertices)+'}'
            v=f'p {partial}' if partial<5 else f't {partial-5}'
            fa,fb=m.endpoint_feasibility(mask,partial)
            ia=cindex[tuple(fa['coefficients'])];ib=cindex[tuple(fb['coefficients'])]
            lines += [f'  · refine sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl',
                      f'      w hw.nonneg hw.mass ({F} : Finset Vertex) ({v}) (by decide) ?_ ?_ ?_',
                      f'    · convert h{ia} using 1 <;> norm_num [sum_weights, p, t, Fin.sum_univ_succ, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> ring',
                      f'    · convert h{ib} using 1 <;> norm_num [sum_weights, p, t, Fin.sum_univ_succ, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> ring',
                      '    · convert hmargin using 1 <;> norm_num [sum_weights, Adj, p, t, Fin.sum_univ_succ, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> ring']
        lines += ['',f'#print axioms {name}_sparse_half','']
    lines += ['end W22Vega13.Generated','']
    destination.write_text('\n'.join(lines))
    print(json.dumps({'path':str(destination),'bytes':destination.stat().st_size,'active_endpoints':len(active),
                      'nonnegative_terms':len(terms),'common_denominator':D}))

if __name__=='__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3])
