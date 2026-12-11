"""Reproducibly apply the minimal q-leaf extension to pinned exact verifiers."""
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
INPUTS = Path(sys.argv[1])
OUT = HERE / 'rational-squares'
OUT.mkdir(exist_ok=True)


def replace_once(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new, 1)


raw = (INPUTS / 'verify_rlt.py').read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'e3d42151539e638de3d6ddcea6cece0910b5d2653defd96c466d82d9e4b92cc8'
support = (INPUTS / 'verify.py').read_bytes()
assert hashlib.sha256(support).hexdigest() == '28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667'
(OUT / 'verify.py').write_bytes(support)
s = raw.decode('utf-8')
s = replace_once(s, '    def leaf(proof):\n', '    def leaf(proof, squares=()):\n')
s = replace_once(s, '        total = F(0)\n', '''        # A q leaf may add arbitrary homogeneous squares. They are NOT
        # added to rows: no sign assumption about their normal is introduced.
        for normal, weight in squares:
            require(isinstance(normal, list) and len(normal)==N and
                    all(type(x) is int for x in normal), "invalid square normal")
            q = F(weight)
            require(q>=0, "negative square multiplier")
            remain = [v-q*x for v,x in zip(remain,product(normal,normal))]
        total = F(0)
''')
s = replace_once(s, '        stats.append({"product_multipliers":len(terms),"feasible_halves":len(halves),\n',
'''        stats.append({"product_multipliers":len(terms),"feasible_halves":len(halves),
                      "square_multipliers":len(squares),
''')
s = replace_once(s, '        elif node[0]=="b":\n', '''        elif node[0]=="q":
            require(len(node)==2 and isinstance(node[1],list) and
                    len(node[1])==3, "square leaf structure")
            terms, halves, squares = node[1]
            require(isinstance(squares,list), "square list")
            leaf([terms,halves],squares)
        elif node[0]=="b":
''')
s = '''# Original W9061604 verifier: cab699ae1168696a0bef6ff3be234429737df6b2.
# q-leaf extension: sess-20261211-2255-82f0. Legacy r checks are unchanged.
# Schema: ["q", [products, halves, [[integer_normal, nonnegative_weight], ...]]].
''' + s
(OUT / 'verify_rlt_squares.py').write_bytes(s.encode('utf-8'))

# Independent matrix implementation. The earlier r-only review file is kept
# byte-for-byte, and this separate copy recomputes the new terms differently.
matrix = (HERE / 'independent_packet_review.py').read_bytes()
assert hashlib.sha256(matrix).hexdigest() == '7065642dd4c99fa6f3043fc7fc179d35d2fa5fc5f64ea739f38c948163fc325c'
t = matrix.decode('utf-8')
t = replace_once(t, '        assert node[0] == "r" and len(node) == 2\n        products, halves = node[1]\n',
'''        assert node[0] in ("r", "q") and len(node) == 2
        if node[0] == "r":
            products, halves = node[1]
            squares = []
        else:
            products, halves, squares = node[1]
            assert isinstance(squares, list)
''')
t = replace_once(t, '        weight = Q(0)\n', '''        for normal, text in squares:
            assert isinstance(normal, list) and len(normal) == N
            assert all(type(x) is int for x in normal)
            q = Q(text)
            assert q >= 0
            rational_normal = tuple(map(Q, normal))
            subtract_scaled(residual, q, matrix_product(rational_normal, rational_normal))
        weight = Q(0)
''')
t = replace_once(t, '        leaves.append({"depth": depth, "products": len(products), "halves": len(halves),\n',
'''        leaves.append({"depth": depth, "products": len(products), "halves": len(halves),
                       "squares": len(squares), "leaf_tag": node[0],
''')
t = replace_once(t, '        "product_multipliers": sum(x["products"] for x in leaves),\n',
'''        "product_multipliers": sum(x["products"] for x in leaves),
        "square_multipliers": sum(x["squares"] for x in leaves),
        "r_leaves": sum(x["leaf_tag"] == "r" for x in leaves),
        "q_leaves": sum(x["leaf_tag"] == "q" for x in leaves),
''')
t = '# q-leaf extension of the independent exact symmetric-matrix review.\n' + t
(OUT / 'independent_square_review.py').write_bytes(t.encode('utf-8'))
manifest = {
    'source_commit': 'cab699ae1168696a0bef6ff3be234429737df6b2',
    'original_verifier_sha256': hashlib.sha256(raw).hexdigest(),
    'original_matrix_reviewer_sha256': hashlib.sha256(matrix).hexdigest(),
    'schema': ['q', ['products', 'halves', [['integer normal of length N', 'nonnegative rational weight']]]],
    'files': {name: {'bytes': (OUT / name).stat().st_size,
                     'sha256': hashlib.sha256((OUT / name).read_bytes()).hexdigest()}
              for name in ('verify_rlt_squares.py', 'independent_square_review.py', 'verify.py')},
}
(OUT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps(manifest, indent=2))
