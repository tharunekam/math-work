"""Emit fixed-degree identities for the original graph and its two ray selectors."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import re
import sys


def sha(p):
    return sha256(Path(p).read_bytes()).hexdigest()


def main():
    template, bridge, dest, receipt = map(Path, sys.argv[1:])
    assert sha(bridge) == '779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'
    text = bridge.read_text().split('namespace W113Vega13.FlatVega\n')[-1]
    literal = re.search(r'def masks : Fin 13 → ℕ := !\[([^\]]+)\]', text).group(1)
    masks = [int(x) for x in literal.split(',')]
    assert len(masks) == 13
    adj = lambda i, j: bool(masks[i] >> j & 1)
    assert all(adj(i,j)==adj(j,i) for i,j in product(range(13),repeat=2))
    assert not any(adj(i,i) for i in range(13))
    edges = [(i,j) for i in range(13) for j in range(i+1,13) if adj(i,j)]
    assert len(edges) == 28
    cycle = {0,5,6,7,8}
    rows = [({0,1,4,6,9,10,11},7,'left','leftPivot'),({0,1,4,6,9,11},10,'right','rightPivot')]
    bounds = [(Q(0),Q(13,18)),(Q(13,18),Q(1))]
    co = [(338,-416,328),(0,260,40)]
    pieces = []
    for index,(full,pivot,name,pivot_name) in enumerate(rows):
        v = [(26,-16) if k in cycle else (0,10) for k in range(13)]
        s = [v[k] if k in full else (0,0) for k in range(13)]
        s[pivot] = (65-sum(z[0] for z in s), -sum(z[1] for z in s))
        cost = (sum(s[i][0]*s[j][0] for i,j in edges),
                sum(s[i][0]*s[j][1]+s[i][1]*s[j][0] for i,j in edges),
                sum(s[i][1]*s[j][1] for i,j in edges))
        assert cost == co[index]
        assert sum(z[0] for z in s)==65 and sum(z[1] for z in s)==0
        for t in bounds[index]:
            assert all(0 <= a+b*t <= c+d*t for (a,b),(c,d) in zip(s,v))
        pieces.append({"full": sorted(full), "pivot": pivot, "scaled_vector_affine": s,
                       "undirected_polynomial": cost, "closed_interval": [str(t) for t in bounds[index]]})
    b=Q(13,18)
    assert all(a+b*c == i+b*j for (a,c),(i,j) in zip(
        pieces[0]["scaled_vector_affine"], pieces[1]["scaled_vector_affine"]))
    special = {}
    for t, wanted in [(Q(0),Q(1,50)),(b,Q(1,81)),(Q(1),Q(3,169)),(Q(26,41),Q(1,82))]:
        a, linear, quadratic = co[int(t > b)]
        actual = (a+linear*t+quadratic*t*t)/16900
        assert actual == wanted
        special[str(t)] = str(actual)
    energy_rows = []
    for i in range(13):
        neigh = " + ".join(f"x {j}" for j in range(13) if adj(i,j))
        tests = ", ".join(f"if_{'pos' if adj(i,j) else 'neg'} (by decide : {'' if adj(i,j) else '¬ '}graph {i} {j})"
                          for j in range(13))
        energy_rows.extend([f"private theorem row{i} (x : V → ℝ) :",
             f"    (∑ j, if graph {i} j then x {i} * x j else 0) = x {i} * ({neigh}) := by",
             "  rw [sum13]",f"  simp only [{tests}]","  ring",""])
    polynomial = ' + '.join(f"x {i} * x {j}" for i,j in edges)
    energy_rows+=["/-- The original graph's ordered energy counts its 28 unordered edges twice. -/",
              "theorem original_energy_formula (x : V → ℝ) :",f"    energy graph x = 2 * ({polynomial}) := by",
              "  unfold energy","  rw [sum13, "+', '.join(f"row{i}" for i in range(13))+"]","  ring"]
    source=template.read_text().replace('ENERGY_ROWS', '\n'.join(energy_rows))
    for full,pivot,name,pivot_name in rows:
        codes=['high t' if i in full and i in cycle else 'low t' if i in full
               else f'{pivot_name} t' if i==pivot else '0' for i in range(13)]
        decl = [f"noncomputable def {name} (t : ℝ) (i : V) : ℝ :=", "  match i.val with"]
        # Distinct numerical patterns are explicit so evaluation at any Fin 13 input reduces by rfl.
        decl += [f"  | {k} => {expr}" for k,expr in enumerate(codes) if expr!='0']
        decl += ["  | _ => 0",""]
        for k,expr in enumerate(codes):
            decl.append(f"private theorem {name}_{k} (t : ℝ) : {name} t {k} = {expr} := rfl")
        source=source.replace(name.upper()+'_DECL','\n'.join(decl))
        source=source.replace(name.upper()+'_EVAL',', '.join(f'{name}_{k}' for k in range(13)))
    dest.write_text(source)
    receipt.write_text(json.dumps({"generator_sha256": sha(__file__),"template_sha256": sha(template),
        "canonical_bridge_sha256": sha(bridge),"source_sha256": sha(dest),
        "canonical_masks":masks,"unordered_edges":edges,"pieces":pieces,"capacity_denominator":130,
        "cost_denominator":16900,"switch_same_vector":True,
        "costs":special},
        indent=2,sort_keys=True)+'\n')


if __name__ == '__main__':
    main()
