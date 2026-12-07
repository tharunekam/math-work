"""Replay the original Vega16 face maps, the all-index circular check and the common radius."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import argparse
import json

BASE = Path(__file__).resolve().parent
ORIGINAL_SHA = "4ab15c28b16aca4b5c4ae9c2e2a483360522abaea0a9114ec0dbd32df187df52"
DELETION_SHA = "e51f7422a30a96a129f4a4cb015f29f0b189510cdc4abe11794cb33baca1920c"


def read(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest
    return json.loads(data)


def indices(mask):
    return [i for i in range(16) if mask >> i & 1]


def triangle_free(rows):
    for i, row in enumerate(rows):
        assert not (row >> i & 1)
        assert all(bool(row >> j & 1) == bool(rows[j] >> i & 1) for j in range(len(rows)))
        assert all(not (row & rows[j]) for j in range(len(rows)) if row >> j & 1)


def coloring_test(mask, rows):
    """Enumerate all proper colourings with the first physical vertex fixed at colour zero."""
    sites = sorted(indices(mask), key=lambda x: (-(rows[x] & mask).bit_count(), x))
    levels = [0, 0, 0]
    answers = [0, 0]
    def visit(depth):
        if depth == len(sites):
            answers[0] += 1
            live = mask
            while live:
                previous = live
                for color, level in enumerate(levels):
                    for v in indices(level & live):
                        if not rows[v] & live & levels[(color - 1) % 3]:
                            live ^= 1 << v
                if previous == live:
                    return
            answers[1] += 1
            return
        v = sites[depth]
        for color in (range(3) if depth else (0,)):
            if not rows[v] & levels[color]:
                levels[color] ^= 1 << v
                visit(depth+1)
                levels[color] ^= 1 << v
    visit(0)
    return answers


def main(original, deletion):
    data = read(original, ORIGINAL_SHA)
    rigid = read(deletion, DELETION_SHA)
    assert rigid['vega13_equality_blob'] == '64e92b6e300ca963f58f6c3ecfdf475ed98369f5'
    A = data['source_rows']
    H = data['host_Vega13_rows']
    assert H == rigid['vega13_adjacency'] and len(A) == 16 and len(H) == 13
    triangle_free(A)
    triangle_free(H)
    witnesses = [[], []]
    edge_images = [0, 0]
    for k, key in enumerate(['maps_to_Vega13', 'maps_to_Andrasfai_F4']):
        for s, phi in data[key].items():
            domain = int(s)
            assert indices(domain) == [i for i, image in enumerate(phi) if image >= 0]
            assert all(phi[i] < (13,11)[k] for i in indices(domain))
            for i in indices(domain):
                for j in indices(domain & ((1<<i)-1) & A[i]):
                    assert (H[phi[i]] >> phi[j] & 1) if k == 0 else (4 <= (phi[i]-phi[j]) % 11 <= 7)
                    edge_images[k] += 1
            witnesses[k].append(domain)
    inside = [{m for m in range(65536) if any((m & a) == m for a in domains)} for domains in witnesses]
    combined = inside[0] | inside[1]
    residue = sorted(set(range(65536)) - combined)
    maximal = [m for m in sorted(combined) if all(m | (1 << j) not in combined for j in indices(65535 ^ m))]
    census = {str(m): coloring_test(m, A) for m in residue}
    assert all(x[1] == 0 for x in census.values())
    assert [len(inside[0]), len(inside[1]), len(combined), len(residue)] == [65268,54784,65420,116]
    assert sum(x[0] > 0 for x in census.values()) == 92
    assert sum(x[0] == 0 for x in census.values()) == 24
    # The two dropped site coordinates have norms <= 16 under the substitution.
    norm = (100*(120 + Fraction(31,2)*15)+2)*256
    assert norm < 2**24
    exponent = 1
    prior = 0
    for k in range(14):
        prior += exponent
        exponent = 1+2*exponent
    assert prior == 32752 and exponent == 32767
    assert 28+prior+(24-1).bit_length() == 32785
    # The useful, much wider physical collar wherever the original cap has literal slack.
    bound = Fraction(999999,50000000)
    new = Fraction(1,50)
    coefficient = Fraction(39,200)-2*bound
    radius = (new-bound)/coefficient
    quadratic = bound-Fraction(39,200)+Fraction(1,16)
    assert radius == Fraction(1,7750002) and quadratic < 0
    assert (1-radius)**2*bound + radius*(1-radius)*Fraction(39,200) + radius**2/16 < new
    return {'source_sha256': ORIGINAL_SHA, 'source_commit': 'bac67835c58b4004518adc79ef1bef5bb8550577',
            'source_undirected_edges': sum(x.bit_count() for x in A)//2,
            'host_map_counts': list(map(len,witnesses)), 'edge_images': edge_images,
            'Vega13_domains': len(inside[0]), 'A4_domains': len(inside[1]), 'union':len(combined),
            'maximal_domains_in_union':maximal, 'excluded_from_union': len(residue),
            'colours_first_vertex_fixed': {m:counts[0] for m,counts in census.items()},
            'acyclic_colourings_in_residue':sum(x[1] for x in census.values()),
            'univariate_projection': {'initial_norm_upper': int(norm),'initial_log_height': 24,
             'eliminations':14,'sum_degree_exponents':prior,'final_degree_exponent':exponent,
             'log_height_bound_exponent':32785,'closed_radius':'2^(-2^32786)'},
            'physical_sparse_cap_collar': {'normalized_cap':'39/100','subregion_bound':str(bound),
             'outside_mass_through': str(radius), 'quadratic_coefficient': str(quadratic)}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--original', type=Path, default=BASE.parent/'vega16-support-certificates.json')
    parser.add_argument('--deletions', type=Path, default=BASE/'Rigid-eleven-site-maps.json')
    args = parser.parse_args()
    print(json.dumps(main(args.original, args.deletions), indent=2))
