"""Independent chain check on the listed bag certificate, with augmented integer Smith forms."""
import json
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from sympy import Matrix, ZZ, zeros
from sympy.matrices.normalforms import smith_normal_form

here = Path(__file__).resolve().parent
root = here.parent / 'finite/checkpoint-2e662270ab6d'
certfile = root / 'nine-vertex-bag-certificate.json'
cert = json.loads(certfile.read_bytes())
assert sha256(certfile.read_bytes()).hexdigest() == '09895585655c1de3623f156dfe7d84b89271f670590bff342b6aaeeb693b1b63'
V = tuple(cert['vertices'])
assert V == tuple(range(9))


def faces(V, n):
    return set(combinations(sorted(V), n))


def include(v, t):
    return tuple(sorted({v, *t}))


def array_faces(items):
    fs = list(map(tuple, items))
    assert len(set(fs)) == len(fs) and all(x == tuple(sorted(set(x))) for x in fs)
    return set(fs)


def boundary(rows, cols):
    ordinals = {t: i for i, t in enumerate(rows)}
    mat = zeros(len(rows), len(cols))
    for j, t in enumerate(cols):
        for i in range(len(t)):
            f = t[:i] + t[i+1:]
            if f in ordinals:
                mat[ordinals[f], j] += (-1)**i
    return mat


def rank_mod2(matrix):
    basis = {}
    for col in range(matrix.cols):
        x = sum((int(matrix[row, col]) % 2) << row for row in range(matrix.rows))
        while x:
            pivot = x.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def verify_complex(T, C, record):
    levels = [faces(V, 0), faces(V, 1), faces(V, 2), T, C]
    for i in range(1, len(levels)):
        for t in levels[i]:
            assert set(t) <= set(V)
            assert faces(t, len(t)-1) <= levels[i-1]
    assert record['f_vector'] == [len(v) for v in levels[1:]]
    maps = [boundary(sorted(levels[i-1]), sorted(levels[i])) for i in range(1,5)]
    for left, right in zip(maps, maps[1:]):
        assert (left*right).is_zero_matrix
    ranks = []
    smith = []
    for d in maps:
        diagonal = smith_normal_form(d, domain=ZZ).diagonal()
        nz = [int(abs(x)) for x in diagonal if x]
        assert nz == [1]*len(nz)
        ranks.append(len(nz))
        smith.append({'matrix_shape':list(d.shape), 'unit_factors':len(nz), 'nonunit_factors':[]})
    assert ranks[0] == 1
    assert all(ranks[i]+ranks[i+1] == len(levels[i+1]) for i in range(3))
    assert ranks[-1] == len(C)
    base = sorted(t for t in levels[2] if 0 not in t)
    nonstar = sorted(t for t in T if 0 not in t)
    assert array_faces(record['triangle_chart_rows']) == set(nonstar)
    signs = [int(boundary(base, sorted(include(0,e) for e in base)).det(method='domain-ge')),
             int(boundary(nonstar, sorted(C)).det(method='domain-ge'))]
    assert signs == [record['signed_degree_two_minor'],record['signed_degree_three_minor']]
    return {'augmented_boundary_smith_forms':smith,'all_boundary_compositions_zero':True,
            'augmented_integral_chain_complex_exact':True,'signed_chart_determinants':signs,
            'f_vector':[len(x) for x in levels[1:]]}


X_t = array_faces(cert['actual_X_triangles'])
X_c = array_faces(cert['actual_X']['tetrahedra'])
Y_t = faces(V,3)
Y_c = array_faces(cert['extension_Y']['tetrahedra'])
first, second = (set(x) for x in cert['bags'])
W = tuple(sorted(first & second))
assert W == tuple(cert['interface']) == (0,1,2,3)
assert first | second == set(V)
first_f = {include(4,t) for t in faces(first-{4},3)}
second_f = {include(6,t) for t in faces(second-{6},3)} - {(1,2,3,6)}
assert X_c == first_f | second_f
both_t = faces(first,3) | faces(second,3)
cross_e = faces(V,2) - faces(first,2) - faces(second,2)
assert X_t == both_t | {include(0,e) for e in cross_e}
assert X_t <= Y_t and X_c <= Y_c and len(Y_t-X_t)==len(Y_c-X_c)==27
assert Y_c-X_c == {include(0,t) for t in Y_t-X_t}
assert all(row in Y_t for row in faces(V,3))
F1, F2 = sorted(first_f), sorted(second_f)
r1 = [rank_mod2(boundary(sorted(faces(first,3)), cols)) for cols in (F1, F1+[W])]
r2 = [rank_mod2(boundary(sorted(faces(second,3)), cols)) for cols in (F2, F2+[W])]
assert r1 == [10,10] and r2 == [19,20]
branch = [t for t in X_t if sum(set(t) <= set(c) for c in X_c)>=3]
assert set.intersection(*(set(t) for t in branch))==set()
avoid = [sum(v not in c for c in X_c) for v in V]
assert min(avoid) > 7 and cert['actual_X']['fewest_original_tetrahedra_avoiding_an_apex']==min(avoid)
results={'independent_method':'Complete augmented Z boundary matrices in degrees 0 through 3, with SymPy Smith normal form. Nonzero invariants are all units, so each image is saturated in its codomain. Together with zero boundary composites and complementary ranks this proves equality to the next kernel over Z.',
         'numerical_source':'Constructed directly from the certified face lists and independently reconstructed bag prescriptions.',
         'X':verify_complex(X_t, X_c, cert['actual_X']),
         'Y':verify_complex(Y_t, Y_c, cert['extension_Y']),
         'old_complex_subset_of_new':True, 'full_2_skeleton':True,'missing_triangles':27,
         'inserted_apex_tetrahedra':27,'first_bag_binary_ranks_before_after_W':r1,
         'second_bag_binary_ranks_before_after_W':r2,'old_tetrahedra_avoiding_apex':avoid,
         'number_of_branch_triangles':len(branch),'common_branch_vertex':[]}
print(json.dumps(results,indent=2))
