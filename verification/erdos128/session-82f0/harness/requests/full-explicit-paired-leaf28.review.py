from pathlib import Path
from fractions import Fraction
from math import lcm
import ast
import datetime
import hashlib
import importlib.util
import json
import re
import sys
sys.dont_write_bytecode = True

ROOT = Path('/workspace/scratch/91ecf0fdc17d/proofscope-82f0')
OWN = Path(__file__).resolve().parent
PREFIX = ROOT / 'verification/erdos128/session-82f0'

def bind(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

graph_path = PREFIX / 'review/rational-squares/independent_square_review.py'
assert bind(graph_path.read_bytes())['sha256'] == '9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af'
spec = importlib.util.spec_from_file_location('sample_graph_review', graph_path)
graph = importlib.util.module_from_spec(spec)
spec.loader.exec_module(graph)
assert len(graph.MAXIMAL) == 20 and len(graph.EDGES) == 28

def collect(tree, path, result):
    if tree[0] == 'b':
        _, normal, bound, ge, le = tree
        assert Fraction(bound) == Fraction(1, 2)
        assert all(x in (0, 1) for x in normal)
        mask = sum(x << i for i, x in enumerate(normal))
        collect(ge, path + [(mask, 1)], result)
        collect(le, path + [(mask, -1)], result)
    else:
        assert tree[0] == 'q'
        result.append((tree, path))

reports = []
expected_path = [(1724,1),(5308,1),(5368,1),(5788,1),(1692,-1),(5496,-1),
                 (5182,1),(6497,-1),(5406,-1),(5391,-1),(4879,1),(3568,1)]
rows = [[-x for x in graph.bits(mask)] for mask in graph.MAXIMAL]
rows += [[int(v in graph.HEAVY) for v in graph.LABELS]]
rows += [[sign*((mask >> i) & 1) for i in range(13)] for mask,sign in expected_path]
betas = [-16]*20+[20]+[20*sign for _,sign in expected_path]
adj = [[int((min(i,j),max(i,j)) in graph.EDGES) for j in range(13)] for i in range(13)]
for mode, filename, digest in [
    ('Baseline', 'full-2-5-compressed.json', '41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'),
    ('Vertices', 'full-2-5-vertices.json', 'c8e077ab4a307349f6fe6da8dc02903334de969418cebc823b5cbe8bfd4df9c2')]:
    raw = (PREFIX / 'search/full-2-5' / filename).read_bytes()
    assert bind(raw)['sha256'] == digest
    packet = json.loads(raw)
    assert packet['alpha'] == '2/5' and packet['orientation'] == []
    leaves = []
    collect(packet['tree'], [], leaves)
    assert len(leaves) == 1694
    leaf, path = leaves[28]
    assert path == expected_path
    source_path = ROOT / f'lemmas/E128Session82f0/FullExplicit/{mode}/Cell0028.lean'
    source = source_path.read_text()
    literal_rows = ast.literal_eval(re.search(r'\{ row := (.*?)\n    beta', source, re.S).group(1).replace('tab ', ''))
    literal_betas = ast.literal_eval(re.search(r'beta := tab (\[[^\n]*\])', source).group(1))
    assert literal_rows == rows and literal_betas == betas
    data_text = source.split('def data : Leaf 33 :=',1)[1].split('set_option',1)[0]
    den = int(re.search(r'den := (\d+)', data_text).group(1))
    products_text = data_text.split('products := tab ',1)[1].split('\n',1)[0]
    products = [[int(i),int(j),str(Fraction(int(w),den))]
                for i,j,w in re.findall(r'⟨(\d+), (\d+), (\d+)⟩', products_text)]
    squares_text = data_text.split('squares := tab ',1)[1].split('\n',1)[0]
    squares = [[ast.literal_eval('['+a+']'),str(Fraction(int(w),den))]
               for a,w in re.findall(r'⟨tab \[([^\]]*)\], (\d+)⟩', squares_text)]
    halves_text = data_text.split('halves := tab ',1)[1].split('\n',1)[0]
    halves = []
    for mask,pivot,weight,lo,hi in re.findall(r'⟨⟨(\d+), (\d+)⟩, (\d+), low(\d+), high(\d+)⟩', halves_text):
        assert lo == hi
        duals = []
        for kind in ['low','high']:
            body = re.search(r'def '+kind+lo+r' : Dual 33 :=\n(.*?)\n\n', source, re.S).group(1)
            dd = int(re.search(r'den := (\d+)', body).group(1))
            mass = ast.literal_eval(re.search(r'massCoeff := (.*)', body).group(1))
            count = int(re.search(r'terms := (\d+)', body).group(1))
            rr = ast.literal_eval(re.search(r'row := tab (\[.*\])', body).group(1))
            cc = ast.literal_eval(re.search(r'coeff := tab (\[.*\])', body).group(1))
            assert len(rr) == len(cc) == count and dd > 0
            dual = ([[0,str(Fraction(mass,dd))]] if mass else [])
            dual += [[i+1,str(Fraction(c,dd))] for i,c in zip(rr,cc)]
            duals.append(sorted(dual))
        halves.append([int(mask),int(pivot),str(Fraction(int(weight),den)),*duals])
    assert ['q',[products,halves,squares]] == leaf
    assert sum(Fraction(x[2]) for x in halves) == 1
    reports.append({'mode':mode,'source':{'path':str(source_path.relative_to(ROOT)),**bind(source_path.read_bytes())},
                    'packet_sha256':digest,'leaf_index':28,
                    'leaf_sha256':hashlib.sha256(json.dumps(leaf,separators=(',',':')).encode()).hexdigest(),
                    'denominator':str(den),'products':len(products),'squares':len(squares),'halves':len(halves),
                    'all_emitted_rational_values_and_capacity_duals_roundtrip_exactly':True,
                    'literal_rows_and_betas_equal_independently_reconstructed_full_threshold_path':True})

def integer(x): return str(x) if x >= 0 else '('+str(x)+')'
def table(xs): return 'tab ['+', '.join(xs)+']'
row_text = table([table([integer(x) for x in row]) for row in rows])
beta_text = table([integer(x) for x in betas])
adj_text = table([table([integer(x) for x in row]) for row in adj])
conclusion = '''∃ t : Fin 13 → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
      (∑ i : Fin 13, ∑ j : Fin 13, (expectedAdj i j : ℝ) * t i * t j) ≤
        (∑ i : Fin 13, w i)^2 / 25'''
guard = '''import E128Session82f0.FullExplicit.Baseline.Cell0028
import E128Session82f0.FullExplicit.Vertices.Cell0028

/- Independent paired full-threshold leaf28 contract. These literal 33 rows
contain the twenty independent bounds beta=-16, the original heavy row,
and exactly twelve signed path rows beta=+/-20. They do not cover the full tree.
The graph below is independently reconstructed from original Vega16 adjacency. -/
set_option autoImplicit false

namespace E128Expected82f0
open scoped BigOperators
open E128Session82f0.Compact

private def tab {α : Type} (xs : List α) : Fin xs.length → α := fun i => xs.get i

private def expectedRows : Fin 33 → Fin 13 → ℤ := '''+row_text+'''
private def expectedBetas : Fin 33 → ℤ := '''+beta_text+'''
private def expectedAdj : Fin 13 → Fin 13 → ℤ := '''+adj_text+'''

'''
for theorem,mode in [('exact_type','Baseline'),('vertices_exact_type','Vertices')]:
    ns = f'E128Session82f0.FullExplicit.{mode}.Cell0028'
    guard += f'''theorem {theorem} (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hrows : ∀ row : Fin 33,
      0 ≤ ∑ i : Fin 13, (((40 * expectedRows row i - expectedBetas row : ℤ) : ℝ) * w i)) :
    {conclusion} := by
  have hs : {ns}.literalSystem.Holds w := hrows
  rw [{ns}.system_match] at hs
  exact {ns}.sound w hw hs

'''
guard += 'end E128Expected82f0\n'
(OWN/'expected.lean').write_bytes(guard.encode())
report = {'reviewed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'scope':'Paired actual full 2/5 leaf28 only; no complete tree or donor acceptance',
          'samples':reports,'signed_path':expected_path,'maximal_independent_masks':list(graph.MAXIMAL),
          'heavy_original_labels':sorted(graph.HEAVY),'original_labels':list(graph.LABELS),
          'compact_graph_edges':graph.EDGES,'independent_graph_source':bind(graph_path.read_bytes()),
          'contract':bind(guard.encode()),'review_script':bind(Path(__file__).read_bytes()),
          'source_review':['system_ext proves equality of the actual row and beta fields using ordinary function extensionality.',
             'Each closed cached CheckLeaf is transported by a kernel-proved equality to the actual d1BaseSystem.append path before applying leaf_sound.',
             'Both independently reconstructed literal guards retain all 33 inequalities with full independent beta=-16 and all 12 signed branch rows.',
             'No additional core theorem, certificate validity, reconstruction result, branch orientation or full-tree premise is assumed.',
             'The complete dominated-half, half-mass and ordered-energy conclusion is literal, using independently reconstructed 13-by-13 Vega adjacency.',
             'All emitted product, square, half and capacity-dual coefficients were parsed from both Lean sources and exactly round-tripped to the previously rational-accepted input leaves.',
             'Existing Compact modules and original donor inputs are unchanged; new sample sources still require strict compilation, fresh kernel, type and named-axiom gates.'],
          'registered_stock_verdict':None,'full_donor_asserted':False}
(OWN/'independent-review.json').write_bytes((json.dumps(report,indent=2,sort_keys=True)+'\n').encode())
print(json.dumps({'guard':bind(guard.encode()),'review':bind((OWN/'independent-review.json').read_bytes()),'samples':reports},indent=2))
