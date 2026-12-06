"""Generate and check the eight finite middle-cost certificates for the nine-vertex witness."""
import argparse
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
L = tuple(range(4))
H = tuple(range(4, 9))
P = list(combinations(L, 2))
Q = list(combinations(H, 2))
T = list(combinations(L, 3))
W = (564, 1081, 1081, 690, 237, 237, 395, 120, 288)
CAP, LOW, NEXT = 122974560, 353551860, 421538112


def bit(mask, i):
    return mask >> i & 1


def primary_profiles(edges):
    rows = []
    for a in L:
        choices = []
        for mask in range(1024):
            def face(b, c):
                return bit(mask, Q.index((b,c)))
            if any(face(b,c)+face(b,d)+face(c,d)+((b,c,d) in edges) in (1,4) for b,c,d in combinations(H,3)):
                continue
            cost = sum(W[a]*W[b]*W[c] for b,c in Q if face(b,c)!=((a,b,c) in edges))
            if cost <= CAP:
                choices.append((mask,cost))
        rows.append(choices)
    return sorted(tuple(v for v,_ in row) for row in product(*rows) if sum(c for _,c in row)==CAP)


def options(a, b):
    return [m for m in range(32) if all(bit(m,h-4)+bit(m,k-4)+bit(a,j)+bit(b,j) not in (1,4)
                                        for j,(h,k) in enumerate(Q))]


def joined(items):
    return ' '.join(map(str,items))


def sum_text(items):
    return ' + '.join(items)


def goals(n):
    return '⟨'+', '.join('?_ ' for _ in range(n)).replace(' ,',',').strip()+'⟩'


def generate_laws():
    lines = ['import W390BoundaryProfiles','import W390BoundaryLayers','',
             '/-! The quartet constraints on the six five-bit light-pair rows. -/',
             'namespace W390WeightedBoundary','','open W390AnchoredWitness','',
             'abbrev PairCompatible (a b : Fin 1024) (s : Fin 32) :=']
    for i,(h,k) in enumerate(Q):
        vals=[f'bit s.val {h-4}',f'bit s.val {k-4}',f'bit a.val {i}',f'bit b.val {i}']
        lines.append('  AllowedCount ('+sum_text(vals)+')'+(' ∧' if i<9 else ''))
    lines += ['',
              'private theorem middle_bit_at (e : Signal) (p : Fin 6) (i : ℕ) (hi : i < 5) :',
              '    bit (middleMask e p).val i =',
              '      (e (light (lightPair p).1) (light (lightPair p).2) (heavyVertex ⟨i, hi⟩) : ℕ) :=',
              '  middle_bit e p ⟨i, hi⟩',
              '',
              'private theorem row_bit_at (e : Signal) (a : Fin 4) (i : ℕ) (hi : i < 10) :',
              '    bit (rowMask e a).val i = (e (light a) (pairAt ⟨i, hi⟩).1 (pairAt ⟨i, hi⟩).2 : ℕ) :=',
              '  row_bit e a ⟨i, hi⟩']
    lines += ['', 'theorem clean_pair (e : Signal) (law : W390LinkVC.CleanLaw e) (p : Fin 6) :',
              '    PairCompatible (rowMask e (lightPair p).1) (rowMask e (lightPair p).2) (middleMask e p) := by',
              '  refine '+goals(10)]
    for i,(h,k) in enumerate(Q):
        rewrites=[f'middle_bit_at e p {h-4} (by decide)',f'middle_bit_at e p {k-4} (by decide)',
                  f'row_bit_at e (lightPair p).1 {i} (by decide)',f'row_bit_at e (lightPair p).2 {i} (by decide)']
        lines += ['  · rw ['+', '.join(rewrites)+']',f'    exact law (light (lightPair p).1) (light (lightPair p).2) {h} {k}']
    lines += ['', 'abbrev InnerLegal (s0 s1 s2 s3 s4 s5 : Fin 32) (v0 v1 v2 v3 : Fin 2) :=']
    for i,t in enumerate(T):
        for h in H:
            vals=[f'(v{i} : ℕ)',*(f'bit s{P.index(p)}.val {h-4}' for p in combinations(t,2))]
            lines.append('  AllowedCount ('+sum_text(vals)+') ∧')
    lines += ['  AllowedCount ((v0 : ℕ) + v1 + v2 + v3)','',
              'theorem clean_inner (e : Signal) (law : W390LinkVC.CleanLaw e) :',
              '    InnerLegal '+joined(f'(middleMask e {p})' for p in range(6)),
              '      '+joined('(e '+joined(t)+')' for t in T)+' := by',
              '  refine '+goals(21)]
    for t in T:
        for h in H:
            rewrites=[f'middle_bit_at e {P.index(p)} {h-4} (by decide)' for p in combinations(t,2)]
            lines += ['  · rw ['+', '.join(rewrites)+']','    exact law '+joined((*t,h))]
    lines += ['  · exact law 0 1 2 3','',
              'def middleTotal (s0 s1 s2 s3 s4 s5 : Fin 32) := '+sum_text([f'middleCost {p} s{p}' for p in range(6)]),
              'abbrev MiddleGap (n : ℕ) := n = 353551860 ∨ 421538112 ≤ n','','end W390WeightedBoundary','']
    return '\n'.join(lines)


def generate_cases(profiles):
    lines=['import W390MiddleLaws','','/-! Restricted five-bit choices and numerical gap certificates. -/',
           'namespace W390WeightedBoundary','','set_option maxRecDepth 16384','set_option maxHeartbeats 12000000','set_option synthInstance.maxSize 4096','']
    counts={}
    for profile in profiles:
        for a,b in P:
            x,y=profile[a],profile[b]
            if (x,y) in counts:
                continue
            selection=options(x,y)
            counts[x,y]=len(selection)
            label=f'choices_{x}_{y}'
            lines += [f'private def {label} : Fin {len(selection)} → Fin 32 := !['+','.join(map(str,selection))+']',
                      f'private theorem cover_{x}_{y} : ∀ m : Fin 32, PairCompatible {x} {y} m →',
                      f'    ∃ i, m = {label} i := by decide +kernel','']
    for n,profile in enumerate(profiles):
        keys=[(profile[a],profile[b]) for a,b in P]
        coords=joined(f'(choices_{a}_{b} i{p})' for p,(a,b) in enumerate(keys))
        lines += [f'private theorem certificate_{n} :',
                  '    '+joined(f'∀ i{p} : Fin {counts[a,b]},' for p,(a,b) in enumerate(keys)),
                  f'    MiddleGap (middleTotal {coords}) ∨',
                  f'      ∀ x y z t : Fin 2, ¬ InnerLegal {coords} x y z t := by',
                  '  decide +kernel','',f'theorem profile_gap_{n} (e : Signal) (law : W390LinkVC.CleanLaw e)']
        lines += [f'    (r{a} : rowMask e {a} = {m})' for a,m in enumerate(profile)]
        actual=joined(f'(middleMask e {p})' for p in range(6))
        lines.append(f'    : MiddleGap (middleTotal {actual}) := by')
        for p,((a,b),(x,y)) in enumerate(zip(P,keys)):
            lines += [f'  obtain ⟨i{p},h{p}⟩ := cover_{x}_{y} (middleMask e {p}) (by',
                      f'    have h := clean_pair e law {p}',
                      f'    change PairCompatible (rowMask e {a}) (rowMask e {b}) (middleMask e {p}) at h',
                      f'    simpa only [r{a},r{b}] using h)']
        lines += [f'  rcases certificate_{n} '+joined(f'i{p}' for p in range(6))+' with bound | impossible',
                  '  · simpa only ['+', '.join(f'← h{p}' for p in range(6))+'] using bound',
                  '  · have actual := clean_inner e law',
                  '    rw ['+', '.join(f'h{p}' for p in range(6))+'] at actual',
                  '    exact (impossible _ _ _ _ actual).elim','']
    lines+=['end W390WeightedBoundary','']
    return '\n'.join(lines), len(counts)


def numeric_audit(profiles,edges):
    result=[]
    for profile in profiles:
        counts={'pair_combinations':0,'costs_requiring_inner_test':0,'legal_completions':0}
        for selection in product(*(options(profile[a],profile[b]) for a,b in P)):
            counts['pair_combinations']+=1
            cost=sum(W[a]*W[b]*W[h] for p,(a,b) in enumerate(P) for h in H
                     if bit(selection[p],h-4)!=((a,b,h) in edges))
            gap=cost==LOW or NEXT<=cost
            if not gap:
                counts['costs_requiring_inner_test']+=1
            for flags in product((0,1), repeat=4):
                if sum(flags) in (1,4):
                    continue
                if any(flags[i]+sum(bit(selection[P.index(p)],h-4) for p in combinations(t,2)) in (1,4)
                       for i,t in enumerate(T) for h in H):
                    continue
                assert gap
                counts['legal_completions']+=1
        result.append(dict(masks=profile, **counts))
    assert sum(r['legal_completions'] for r in result)==105
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir',type=Path,default=HERE.parent)
    parser.add_argument('--reference-dir',type=Path,default=HERE)
    args=parser.parse_args()
    sys.path.insert(0,str(args.reference_dir.resolve()))
    from anchored_obstruction import EDGES
    profiles=primary_profiles(EDGES)
    assert len(profiles)==8
    out=args.output_dir.resolve()
    out.mkdir(exist_ok=True,parents=True)
    cases,count=generate_cases(profiles)
    generated={'W390MiddleCases.lean':cases,'W390MiddleLaws.lean':generate_laws()}
    for name,source in generated.items():
        (out/name).write_text(source)
    result={'compatible_pair_types':count,'profiles':numeric_audit(profiles,EDGES),
            'sha256':{name:sha256(s.encode()).hexdigest() for name,s in generated.items()}}
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
