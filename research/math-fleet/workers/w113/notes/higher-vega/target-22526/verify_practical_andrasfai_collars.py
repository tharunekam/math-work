"""Verify the fibre cardinalities and rational constants in the A2/A3/A4 boundary theorem."""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import argparse
import json
from verify_full_face_collar import ORIGINAL_SHA, DELETION_SHA, read, indices

BASE = Path(__file__).resolve().parent


def fold(image, d, deleted):
    answer = []
    for color in image:
        residue = (color - deleted) % (3*d-1)
        answer.append(residue - 1 - residue//d if color >= 0 and residue else -1)
    return answer


def check_edge_images(source, image, d):
    bound = 3*d-1
    assert all(c == -1 or 0 <= c < bound for c in image)
    checks = 0
    for v in range(16):
        if image[v] < 0:
            continue
        for u in indices(source[v] & ((1<<v)-1)):
            if image[u] >= 0:
                assert d <= (image[v]-image[u]) % bound < 2*d
                checks += 1
    return checks


def folded_fibres(source, image):
    assert len(source) == len(image) == 16
    edge_checks = check_edge_images(source,image,4)
    worst = 0
    for a in range(11):
        smaller = fold(image,4,a)
        edge_checks += check_edge_images(source,smaller,3)
        for b in range(8):
            cycle = fold(smaller,3,b)
            edge_checks += check_edge_images(source,cycle,2)
            worst = max(worst,max(cycle.count(c) for c in range(5)))
    return worst,edge_checks


def numerical(K):
    s = Q(3,100*K)
    assert s <= Q(3,100)
    D = s*s/8
    R2 = 3*s*s/40
    R3,R4 = R2/24,R2/288
    assert R2/4 == Q(3,20)*D
    assert (1-R2)*(Q(1,5)-2*D-K*s) > Q(1,6) > Q(19,115)
    assert 1/(1+15*D) > Q(99,100)
    penalty = Q(99,100)**2*s*s/2
    movement = 15*D/4
    assert penalty - movement > R2/4
    for d,r,previous in [(3,R3,R2),(4,R4,R3)]:
        delta_upper = Q(1,3*d-1)
        beta = Q(3*(d-2),5)
        linear = beta*(4-beta*delta_upper)/200
        assert linear*(previous-r) > r/4
    return {'K':K,'site_cut':str(s),'imbalance_cut':str(D), 'A2_radius':str(R2),
            'A3_radius':str(R3),'A4_radius':str(R4)}


def main(original, deletion):
    src = read(original, ORIGINAL_SHA)
    maps = read(deletion, DELETION_SHA)
    A = src['source_rows']
    whole = {}
    projected = {}
    for mask, phi in src['maps_to_Andrasfai_F4'].items():
        whole[mask] = folded_fibres(A,phi)
    for mask, rows in maps['targets'].items():
        for row in rows:
            if row['target'] != 'A4':
                continue
            full = [-1]*16
            for i, c in zip(row['sites'],row['image'],strict=True):
                full[i] = c
            projected[f"{mask}-minus-{row['deleted']}"] = folded_fibres(A,full)
    assert len(whole)==10 and {v[0] for v in whole.values()}=={4}
    assert len(projected)==4 and {v[0] for v in projected.values()}=={3}
    count = sum(any(m & int(w) == m for w in whole) for m in range(65536))
    assert count == 54784
    return {'original_sha256': ORIGINAL_SHA, 'eleven_site_maps_sha256': DELETION_SHA,
            'closed_faces': count, 'A4_domains': whole, 'specific_eleven_site_domains': projected,
            'original_twice_folded_colourings':88*(len(whole)+len(projected)),
            'all_source_edge_images':sum(x[1] for x in list(whole.values())+list(projected.values())),
            'rational_cases':[numerical(k) for k in (1,3,4,6,12)],
            'balanced_incidence':[[int(j==i or j==(i+2)%5) for j in range(5)]for i in range(5)]}


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--original', type=Path, default=BASE.parent/'vega16-support-certificates.json')
    p.add_argument('--deletions', type=Path, default=BASE/'Rigid-eleven-site-maps.json')
    args = p.parse_args()
    print(json.dumps(main(args.original,args.deletions),indent=2))
