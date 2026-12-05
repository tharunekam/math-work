"""Emit a kernel-checkable Lean theorem for one planar distance certificate.

The input format is the public format in alonamit1729/planar-distance-sets,
commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1, seven-distances/certificates.
Download the JSONL from that source and select the lexicographic edge labels:

  python emit_pattern_certificate.py level5.jsonl 0012132322 > FiveSiteCertificate.lean

Only numbers obtained by parsing JSON as integers are interpolated in Lean.
The Lean proof checks the polynomial identity with ring; it never assumes it.
"""
import argparse
import gzip
import itertools
import json
from pathlib import Path


def load_certificate(source, pattern):
    opener = gzip.open if source.suffix == '.gz' else open
    with opener(source, 'rt') as stream:
        for line in stream:
            candidate = json.loads(line)
            if candidate['pattern'] == pattern:
                return candidate
    raise ValueError('Requested complete edge pattern is absent from the input')


def coef(value):
    return str(value) if value >= 0 else f'({value})'


def var(index):
    return f'x {index}'


def product(factors):
    return ' * '.join(factors) if factors else '1'


def power(base, exponent):
    return base if exponent == 1 else f'({base})^{exponent}'


def polynomial(terms):
    return ' + '.join(product([coef(c)] + [power(var(i), e) for i, e in enumerate(exps) if e])
                      for c, exps in terms) or '0'


def determinant(m):
    a,b,c,d,e,f,g,h,i = m
    return (f'{a} * ({e} * {i} - {f} * {h}) -\n'
            f'      {b} * ({d} * {i} - {f} * {g}) +\n'
            f'      {c} * ({d} * {h} - {e} * {g})')


def emit(cert):
    def ints(obj):
        return all(ints(v) for v in obj) if isinstance(obj,list) else type(obj) is int
    for key in ('n','pattern','scale','product','terms'):
        if not ints(cert[key]):
            raise ValueError(f'noninteger in {key}')
    n = cert['n']; pattern = cert['pattern']; k = max(pattern)+1
    pairs = list(itertools.combinations(range(n),2))
    if len(pairs)!=len(pattern) or set(pattern)!=set(range(k)) or not cert['scale']:
        raise ValueError('Malformed distance pattern or scale')
    colors = dict(zip(pairs,pattern))
    def length(i,j):
        return '0' if i==j else var(colors[tuple(sorted((i,j)))])
    def hyp(i,j): return f'h_{i}_{j}'
    def sq(i,j): return f'sqDist (p {i}) (p {j})'
    def triple(sites): return '!['+', '.join(f'p {i}' for i in sites)+']'
    diag_rev=set(); info=[]
    for origin,rows,cols,multiplier in cert['terms']:
        if any(len(t)!=3 or len(set(t))!=3 or origin in t or any(i<0 or i>=n for i in t) for t in (rows,cols)) or not 0<=origin<n:
            raise ValueError('Invalid minor indices')
        if any(len(powers)!=k or any(e<0 for e in powers) for _,powers in multiplier):
            raise ValueError('Invalid polynomial multiplier')
        cells=list(itertools.product(rows,cols))
        entries=[(f'({length(origin,i)} + {length(origin,j)} - {length(i,j)})') for i,j in cells]
        raw=[f'(entry (p {origin}) (p {i}) (p {j}))' for i,j in cells]
        directed=sorted({pair for i,j in cells for pair in ((origin,i),(origin,j),(i,j))})
        diag_rev.update((i,j) for i,j in directed if i>=j)
        info.append((origin,rows,cols,polynomial(multiplier),determinant(entries),determinant(raw),directed))
    name='exclude_'+'_'.join(map(str,pattern))
    out=['import MixedGram','import Mathlib.Data.Fin.VecNotation','import Mathlib.Tactic.NormNum','',
         '/-! Certificate data from alonamit1729/planar-distance-sets,',
         'commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. The theorem checks its identity by `ring`. -/',
         'namespace Erdos132.PatternCertificate','open Erdos132.PlanarGram Erdos132.MixedGram','',
         '/-- This exact edge-colouring has no realization by distinct points in the Euclidean plane. -/',
         f'theorem {name} (p : Fin {n} → Plane) (x : Fin {k} → ℝ)',
         '    (hp : Function.Injective p) (hx : Function.Injective x)']
    out.extend(f'    ({hyp(i,j)} : {sq(i,j)} = {length(i,j)})' for i,j in pairs)
    out.append('    : False := by')
    for i,j in sorted(diag_rev):
        if i==j:
            out.append(f'  have {hyp(i,j)} : {sq(i,j)} = 0 := by simp [sqDist]')
        else:
            out.extend([f'  have {hyp(i,j)} : {sq(i,j)} = {length(i,j)} := by',
                        f'    calc {sq(i,j)} = {sq(j,i)} :=',
                        f'           congrArg (fun t : ℝ => t^2) (dist_comm (p {i}) (p {j}))',
                        f'         _ = {length(i,j)} := {hyp(j,i)}'])
    for t,(origin,rows,cols,weight,expanded,raw,directed) in enumerate(info):
        out.extend([f'  let m{t} : ℝ := {expanded}',f'  have zero{t} : m{t} = 0 := by',
                    f'    have h := minor_zero (p {origin}) {triple(rows)} {triple(cols)}',
                    f'    change {raw} = 0 at h',
                    f'    simpa only [m{t}, entry, '+', '.join(hyp(i,j) for i,j in directed)+'] using h'])
    factors=[coef(cert['scale'])];nz=f'(by norm_num : ({coef(cert["scale"])} : ℝ) ≠ 0)'
    for t,(ids,exponent) in enumerate(cert['product']):
        if not (1<=len(ids)<=2 and 0<=min(ids) and max(ids)<k and len(set(ids))==len(ids) and exponent>=1):
            raise ValueError('Invalid nonzero factor')
        if len(ids)==1:
            a=ids[0]; i,j=next(pair for pair in pairs if colors[pair]==a); term=var(a)
            out.extend([f'  have nz{t} : {term} ≠ 0 := by',f'    rw [← {hyp(i,j)}]',
                        f'    exact ne_of_gt (sqDist_pos (hp.ne (by decide : ({i} : Fin {n}) ≠ {j})))'])
        else:
            i,j=ids; term=f'({var(i)} - {var(j)})'
            out.append(f'  have nz{t} : {term} ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : ({i} : Fin {k}) ≠ {j}))')
        factors.append(power(term,exponent)); nzt=f'nz{t}' if exponent==1 else f'(pow_ne_zero {exponent} nz{t})';nz=f'(mul_ne_zero {nz} {nzt})'
    lhs=product(factors); rhs=' + '.join(f'({row[3]}) * m{i}' for i,row in enumerate(info)) or '0'
    out.extend([f'  have identity : {lhs} = {rhs} := by',
                '    dsimp only ['+', '.join(f'm{i}' for i in range(len(info)))+']','    ring',
                f'  have nonzero : {lhs} ≠ 0 := {nz}','  apply nonzero',
                '  rw [identity, '+', '.join(f'zero{i}' for i in range(len(info)))+'] <;> ring',
                '','end Erdos132.PatternCertificate','',f'#print axioms Erdos132.PatternCertificate.{name}'])
    return '\n'.join(out)+'\n'


def emit_compact(cert):
    # The expanded emitter also checks the shape of every untrusted input field.
    emit(cert)
    n=cert['n']; pat=cert['pattern']; k=max(pat)+1
    cols=dict(zip(itertools.combinations(range(n),2),pat))
    def vec(items): return '!['+', '.join(map(str,items))+']'
    def label(i,j): return 0 if i==j else cols[tuple(sorted((i,j)))]
    table=vec(vec(label(i,j) for j in range(n)) for i in range(n))
    name='P'+'_'.join(map(str,pat))
    weights=[polynomial(t[3]) for t in cert['terms']]
    needed=any('x ' in w for w in weights); terms='(terms x)' if needed else 'terms'
    entries=[f'(({w}), ⟨{base}, {vec(r)}, {vec(c)}⟩)' for (base,r,c,_),w in zip(cert['terms'],weights)]
    out=['import PatternSoundness','import Mathlib.Data.Fin.VecNotation','import Mathlib.Tactic.NormNum','',
         '/-! Data from alonamit1729/planar-distance-sets, commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. -/',
         f'namespace Erdos132.CompactPattern.{name}',
         'open Erdos132.PlanarGram Erdos132.MixedGram Erdos132.PatternSoundness','',
         f'def colours : Fin {n} → Fin {n} → Fin {k} :=',f'  {table}','',
         'noncomputable def terms'+(f' (x : Fin {k} → ℝ)' if needed else '')+f' : List (ℝ × MinorIndex (Fin {n})) :=',
         '  ['+',\n   '.join(entries)+']','',
         f'theorem impossible (p : Fin {n} → Plane) (hp : Function.Injective p)',
         f'    (x : Fin {k} → ℝ) (hx : Function.Injective x)',
         '    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colours i j)) : False := by']
    proof=f'(by norm_num : ({coef(cert["scale"])} : ℝ) ≠ 0)'
    for i,(ids,e) in enumerate(cert['product']):
        if len(ids)==1:
            out.append(f'  have nz{i} := colour_ne_zero p hp colours x edge (by decide) {ids[0]}')
        else:
            a,b=ids
            out.append(f'  have nz{i} : x {a} - x {b} ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : ({a} : Fin {k}) ≠ {b}))')
        factor=f'nz{i}' if e==1 else f'(pow_ne_zero {e} nz{i})';proof=f'(mul_ne_zero {proof} {factor})'
    # Definitional equality evaluates the concrete finite colour tables while
    # x remains symbolic. Keeping the exact right-associated sum matches minorSum.
    rhs = '0'
    def distance(i, j):
        return '0' if i == j else var(label(i, j))
    for (base, rows, columns, _), weight in reversed(list(zip(cert['terms'], weights))):
        cells = [f'({distance(base,i)} + {distance(base,j)} - {distance(i,j)})'
                 for i in rows for j in columns]
        rhs = f'({weight}) * ({determinant(cells)}) + ({rhs})'
    out.extend([f'  apply excludes_pattern p colours x edge {terms} {proof}',
                f'  change _ = {rhs}', '  ring','',
                f'end Erdos132.CompactPattern.{name}','',f'#print axioms Erdos132.CompactPattern.{name}.impossible'])
    return '\n'.join(out)+'\n'


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compact',action='store_true',help='use shared symbolic pattern soundness')
    parser.add_argument('source',type=Path)
    parser.add_argument('pattern',help='complete edge-colour sequence, comma-separated or single digits')
    args=parser.parse_args(); labels=args.pattern.split(',') if ',' in args.pattern else list(args.pattern)
    render=emit_compact if args.compact else emit
    print(render(load_certificate(args.source,list(map(int,labels)))),end='')
