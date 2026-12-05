"""Render the certificate for Paulo Geyer's registered H2 using W93's checked RUP calculus."""
import argparse
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import re
from encoder import TARGET, PINS, instance

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
W93 = ROOT / 'geometry-h4/source'
W126 = ROOT / 'geometry-h1'
PARENT = TARGET.rsplit('.', 1)[0].replace('.', '_')
TYPE = 'OMA.R_' + PARENT + '.H2'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bridge(template):
    canonical = (HERE / 'canonical-reduction.lean').read_bytes()
    assert hashlib.sha1(b'blob ' + str(len(canonical)).encode() + b'\0' + canonical).hexdigest() == 'cd54fd00d3bd3436a560df5b6d2f69d7e9cbec06'
    h2 = canonical.decode().split('def H2 : Prop :=', 1)[1].split('joined 4 4 ∨ joined 5 3', 1)[0]
    groups = re.findall(r'\((g \d+ \d+ \d+ = (?:true|false)(?: ∧ g \d+ \d+ \d+ = (?:true|false))*)\) →', h2)
    assert list(map(lambda g: g.count(' ∧ ') + 1, groups)) == [4, 2, 2]
    pins = [(int(a), int(b), int(c), v == 'true') for g in groups
            for a,b,c,v in re.findall(r'g (\d+) (\d+) (\d+) = (true|false)', g)]
    assert tuple(pins) == PINS
    tail = template[template.index('namespace W93Bridge'):]
    left = tail.index('theorem semanticToH1')
    cases = tail.index('  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h', left)
    body = tail[cases:tail.index('theorem OMA.solution :', cases)]
    premises = ' →\n      '.join(g.replace(' ∧ ', ' → ') for g in groups)
    return tail[:left] + f'''theorem semanticToW246
    (solve : ∀ g : Coloring, Packet g →
      {premises} → Outcome g) :
    {TYPE} := by
  intro g
  dsimp only
  intro hp no5 _ no6 central outer last
  obtain ⟨h0,h1,h2,h3⟩ := central
  obtain ⟨h4,h5⟩ := outer
  obtain ⟨h6,h7⟩ := last
  rcases solve g hp h0 h1 h2 h3 h4 h5 h6 h7 with h | h | h | h
''' + body + f'''theorem OMA.solution : {TYPE} := by
  apply W93Bridge.semanticToW246
  intro h hp h0 h1 h2 h3 h4 h5 h6 h7
  apply W93Geom.finiteOutcome h hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
'''


def data(trace):
    variables, rows = instance(W126 / 'geometric_cnf.py')
    raw = gzip.decompress(trace.read_bytes())
    derived = {}
    for line in raw.splitlines():
        words = line.split()
        if not words or words[0] == b'c' or words[1] == b'd':
            continue
        nums = list(map(int, words))
        j = nums[0]
        k = nums.index(0)
        assert nums[-1] == 0 and j > len(rows) and j not in derived
        derived[j] = (nums[1:k], nums[k+1:-1])
        assert derived[j][1] and all(0 < h < j for h in derived[j][1])
    final, = [j for j, (clause, _) in derived.items() if not clause]
    keep = set()
    pending = [final]
    while pending:
        j = pending.pop()
        if j not in keep:
            keep.add(j)
            if j in derived:
                pending.extend(derived[j][1])
    assert all(j in keep for j in derived), 'expected a trimmed certificate'
    order = sorted(keep)
    positions = {j: i for i, j in enumerate(order)}
    base = [j for j in order if j <= len(rows)]
    source = {j: list(rows[j-1][1]) for j in base}
    hints = []
    for j in order[len(base):]:
        ls, ids = derived[j]
        false = set(ls)
        for h in ids:
            avail = [l for l in source[h] if l not in false]
            if not avail:
                break
            assert len(avail) == 1, (j, h)
            false.add(-avail[0])
        else:
            raise ValueError(f'RUP has no conflict at {j}')
        source[j] = ls
        hints.append([positions[h] for h in ids])
    used = sorted({abs(l) for cs in source.values() for l in cs})
    var = {v: i for i, v in enumerate(used)}
    literals = [[2 * var[abs(l)] + int(l > 0) for l in source[j]] for j in order]
    codes = [256*a + 16*b + c + 4096*(kind=='auxiliary') for kind,a,b,c in [variables[i-1] for i in used]]
    dimacs = 'p cnf %d %d\n' % (len(variables),len(rows)) + ''.join(' '.join(map(str,c))+' 0\n' for _,c in rows)
    return dict(literals=literals, hints=hints, codes=codes, ids=base, variables=variables, rows=rows,
                cnf_sha256=digest(dimacs.encode()), lrat_sha256=digest(raw))


def slices(start, end, stride, name, pred, check, join, depth):
    pieces, nodes = [], []
    for i in range(start, end, stride):
        j = min(end, i + stride)
        pieces.append(f'set_option maxRecDepth {depth} in\nset_option maxHeartbeats 0 in\n'
                      f'def {name}{i} : PLift ({pred} {i} {j}) := ⟨{check} (n := {j-i}) (by decide +kernel)⟩\n')
        nodes.append(f'{name}{i}.down')
    while len(nodes) > 1:
        nodes = [f'({join} {nodes[i]} {nodes[i+1]})' if i+1 < len(nodes) else nodes[i] for i in range(0, len(nodes), 2)]
    return ''.join(pieces), nodes[0]


def render(trace, output):
    api = load('w93_renderer', W126 / 'render.py')
    w93 = next((W93 / 'proofs').glob('*.lean')).read_text()
    w126 = (W126 / 'fast-rup/fast-base.lean').read_bytes()
    assert digest(w126) == '355b8f254fc89e0a484efab81469e693b77cfd228a208b34101b0009e409266a'
    d = data(trace)
    lits, hints, codes = d['literals'], d['hints'], d['codes']
    b, n = len(d['ids']), len(lits)
    vw, iw = (2*len(codes)-1).bit_length(), (n-1).bit_length()
    pre = w93[:w93.index('def lit0 : ')]
    pre = pre[pre.index('namespace W93Sem'):]
    header = f'''import OMAReductions.R_{PARENT}
import Mathlib

/-! Credit: @tharunekam. The H2 reduction is by Paulo Geyer (PR 168663).
W40 supplies the geometric clauses, W93 the RUP replay and geometric bridge.
W246 specializes the eight prescribed orientations and supplies a new certificate.
Szekeres and Peters proved the abstract 17-point theorem (2006). -/

'''
    pieces = [header, pre, api.make_dictionary('lit', lits, vw, 5, 6), api.make_dictionary('reason', hints, iw, 7, 8)]
    common = w93[w93.index('def db (i : Nat)'):w93.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice')]
    pieces.append(api.checked_change(common, 'reasonList (i - 4908)', f'reasonList (i - {b})'))
    parts, span = slices(b, n, 24, 'slice', 'Slice', 'sliceOfCheck', 'joinSlices', 100000)
    pieces.extend([parts, f'''theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < {b} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {n-1}) hop inputs (fun i lo hi => {span} i lo (by omega)) {n-1} (by decide)
  have he : db {n-1} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof
'''])
    geo = w93[w93.index('namespace W93Geom'):w93.index('set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef source')]
    geo, count = re.subn(r'(?m)^def physical : Array Nat := #\[.*\]$', api.ar('physical',codes), geo)
    assert count == 1
    units = ','.join('((%d,%d,%d),%s)' % (a,b,c,str(t).lower()) for a,b,c,t in PINS)
    geo, count = re.subn(r'(def units : List W40Rules.Unit := )\[.*?\]', lambda m: m[1]+'['+units+']', geo, flags=re.S)
    assert count == 1
    geo = geo.replace('by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all <;> omega','by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all')
    parts, span = slices(0,b,64,'source','SourceSlice','sourceChecked','sourceJoin',50000)
    pieces.extend([geo, parts, f'''theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ({span} i (Nat.zero_le i) hi)
end W93Geom
''', bridge(w126.decode())])
    text = ''.join(pieces)
    numeric = load('w93_check', W93 / 'cert/check_numeric_submission.py')
    numeric.checked_table(text, 'lit', lits, vw, 5, 6)
    numeric.checked_table(text, 'reason', hints, iw, 7, 8)
    assert text.count('theorem OMA.solution : '+TYPE) == 1 and '"' not in text
    output.write_text(text)
    return dict(target=TARGET,source_bytes=output.stat().st_size,source_sha256=digest(text.encode()),
                cnf_sha256=d['cnf_sha256'],lrat_sha256=d['lrat_sha256'],geometric_inputs=b,
                learned=len(hints),ordered_antecedents=sum(map(len,hints)),physical_variables=len(codes),
                inputs_and_hints_independently_decoded=True,ordered_RUP_replay=True)

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('trace', type=Path)
    p.add_argument('source', type=Path)
    args = p.parse_args()
    print(json.dumps(render(args.trace, args.source), indent=2))
