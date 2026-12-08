"""Emit the normalized compatibility cases as Lean data and native kernel checks."""
from itertools import combinations
from check_mixed_grid import F, FREQ, bits, chart, dominates, normalized_stars


def cases(d, slopes):
    sites, anchor, edges, lengths = chart(d)
    n = len(sites)
    full = (1 << n)-1
    def available(q):
        return q[1] == 0 or q[0]/abs(q[1]) in slopes
    modes = [None] + sorted({q for _,_,q in lengths if not available(q)})
    result = set()
    for diameter in modes:
        allowed = [full]*n
        for i,j,q in lengths:
            good = available(q) if diameter is None else (available(q) or q==diameter) and dominates(diameter,q)
            if not good:
                allowed[i] ^= 1 << j
                allowed[j] ^= 1 << i
        for triple in combinations(bits(edges[anchor]),3):
            star = (anchor,*triple)
            mask = full
            for i in star:
                mask &= allowed[i]
            if any(not mask >> i & 1 for i in star):
                continue
            kept = list(bits(mask))
            def restrict(rows):
                return tuple(sum(1 << h for h,j in enumerate(kept) if rows[i] >> j & 1) for i in kept)
            local_star = sum(1 << h for h,i in enumerate(kept) if i in star)
            result.add((local_star,restrict(edges),restrict(allowed)))
    return sorted(result)


def generate(destination):
    from pathlib import Path
    destination = Path(destination)
    destination.mkdir(parents=True, exist_ok=True)
    groups = {False: [], True: []}
    for idx,d in enumerate(sorted(v for v in normalized_stars() if v[1]>0)):
        f = d[0]/d[1]
        active = {F(2)} if f==2 else {F(2),F(4)} if f==4 else set(FREQ)
        for j,(st,edges,compat) in enumerate(cases(d,active)):
            pairs = [1<<i | 1<<k for i,m in enumerate(edges) for k in bits(m) if i<k]
            name = f'MixedG{idx}C{j}'
            groups[f==2].append(name)
            predicate = 'eightEdges' if f==2 else 'coreExcluded'
            out = f'''import MixedGridCore
namespace Erdos132.MixedGridCore.{name}
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨{st}, {list(edges)}, {list(compat)}, {pairs}⟩
theorem grade : {predicate} data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.{name}
'''
            (destination/(name+'.lean')).write_text(out)
    imports = [f'import {n}' for names in groups.values() for n in names]
    declarations = ['namespace Erdos132.MixedGridCore', 'set_option maxRecDepth 30000', '''private theorem checkedCons {p : Case → Bool} {c : Case} {cs : List Case} (hc : p c = true) (hl : cs.all p = true) : (c::cs).all p = true := by simp only [List.all_cons, hc, hl, Bool.and_self]''']
    for tag,names in groups.items():
        label = 'survivingCharts' if tag else 'excludedCharts'
        predicate = 'eightEdges' if tag else 'coreExcluded'
        declarations += [f'def {label} : List Case := [' + ','.join(n+'.data' for n in names)+']',
                         f'theorem {label}_checked : {label}.all {predicate} = true :=',
                         '  '+''.join('checkedCons '+n+'.grade (' for n in names)+'rfl'+')'*len(names),
                         f'#print axioms {label}_checked']
    declarations += ['''theorem final_bound {c : Case} (h : c ∈ survivingCharts) (choose : Nat → Bool) :
    let mask := selectMask choose ((indices c).filter fun i => !c.star.testBit i) c.star
    isClique c mask = true → edgeCount c mask ≤ 8 :=
  eightEdges_any_choice c choose (List.all_eq_true.mp survivingCharts_checked c h)
#print axioms final_bound
end Erdos132.MixedGridCore''']
    (destination/'MixedGridCensus.lean').write_text('\n'.join(imports+['']+declarations)+'\n')

if __name__=='__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination')
    generate(parser.parse_args().destination)
