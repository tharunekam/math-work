"""Determine the full local-sum and joint Selmer spaces on both twists."""
from pathlib import Path
import ast
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
INPUT = ROOT / 'search2/ratio2-steinberg-arithmetic/selmer-local'
sys.path.insert(0, str(INPUT))
from verify_local import kernel, reduced_basis, residue


def records(name):
    return [json.loads(line) for line in (INPUT / name).read_text().splitlines()]


def span(generators):
    values = {0}
    for row in generators:
        values |= {v ^ row for v in values}
    return values


def main():
    places = {}
    for twist, p, j, ide, dims, images, matching in records('elliptic_places.jsonl'):
        places.setdefault((p,j), {})[twist] = (ide,dims,images,matching)
    units = {(p,j): (d,vs) for p,j,d,vs in records('unit_local.jsonl')}
    sum_equations = []
    differing = []
    for (p,j), (first, second) in sorted((v, [data[1],data[2]]) for v,data in places.items()):
        ids, dims, left, mat = first
        ids2, dims2, right, mat2 = second
        assert (ids,dims,mat) == (ids2,dims2,mat2)
        assert len(left) == len(right) == len(reduced_basis(left)) == len(reduced_basis(right))
        local_sum = reduced_basis(left+right)
        defect = len(local_sum)-len(left)
        if defect:
            differing.append([p,j,defect])
        extra, offset = [0]*19, 0
        for idx, dim in zip(ids,dims,strict=True):
            unit_dim, vals = units[p,idx]
            assert unit_dim == dim
            extra = [row | (new << offset) for row,new in zip(extra,vals,strict=True)]
            offset += dim
        residual = [residue(v,local_sum) for v in mat+extra]
        sum_equations += [sum(((v>>bit)&1)<<i for i,v in enumerate(residual))
                          for bit in range(offset)]
    arch = records('real_rows.jsonl')
    assert [x[1:] for x in arch if x[0]==1] == [x[1:] for x in arch if x[0]==2]
    sum_equations += [row[3] for row in arch if row[0]==1]
    local_sum = span(kernel(sum_equations,43))
    data = json.loads((INPUT/'local_result.json').read_text())
    groups = [span(x['matching_basis']+[a | (b<<24) for a,b in x['mixed_complement']]) for x in data]
    U,V = groups
    common = U & V
    assert local_sum == {u ^ v for u in U for v in V}
    assert [len(x) for x in (U,V,common,local_sum)] == [256,256,64,1024]
    N = 13860996 | (512171<<24)
    C = N ^ 5144968
    assert C in common and N in V-U
    assert common == span(data[0]['matching_basis']+[C])
    prefix = 'CONTROLS OR ANCHOR '
    line, = [s for s in (ROOT/'general/ratio2/true-local/controls.txt').read_text().splitlines() if s.startswith(prefix)]
    points = ast.literal_eval(line[len(prefix):])
    A,B = points[:3],points[3:]
    seen = span(A)&span(B)
    assert span(A)<=common and len(seen)==4 and len(span(B))==32
    mixed = ROOT/'general/ratio2/nonmatching'
    second = [json.loads((mixed/'second-pairing'/f'result_{m}.json').read_text()) for m in (2277420,11248096,12894384)]
    assert all(row['pairing_sign']==-1 and row['original_matching_class'] in (2277420,10649644)
               and row['first_cover_mask']^row['actual_global_control']==row['original_matching_class']
               and row['actual_global_control'] in span(B) for row in second)
    first = json.loads((mixed/'first-pairing'/'pairing.json').read_text())
    assert first['pairing_sign']==1 and first['matching_class']==8404992
    positive = span(B+[8404992])
    assert positive | {2277420^g for g in positive} == span(data[1]['matching_basis'])
    forbidden = span(A)-positive
    assert len(forbidden)==4 and span(A)-forbidden==seen
    return dict(differing_places_p_index_defect=differing,finite_and_real_place_counts=[len(places),len(arch)//2],
                measured_dimensions_each_intersection_sum_of_locals=[8,8,6,10],
                common_matching_basis=data[0]['matching_basis'],common_mixed=[C%2**24,C>>24],
                known_controls=[A,B],known_common_point_masks=sorted(seen),
                twist4_controls_excluded_from_Selmer_corestriction=sorted(forbidden),
                rank_eight_glued_group_index=4)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
