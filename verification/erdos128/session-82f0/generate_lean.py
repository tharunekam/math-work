"""Translate an exact donor RLT certificate into ordinary real-polynomial Lean proofs.

The mathematical proof pattern follows W9061604's attributed StarCore/StarBind.
This generator does not replace verify_rlt.py: it invokes that unchanged checker
on the complete input first. Lean then checks every generated identity itself.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
INPUTS = HERE / 'inputs'
SPEC = importlib.util.spec_from_file_location('donor_graph', INPUTS / 'verify.py')
DONOR = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(DONOR)
LABELS = tuple(DONOR.bits(24574))
N = len(LABELS)
EDGES = tuple(sorted((LABELS.index(i), LABELS.index(j))
                     for i, j in DONOR.vega_edges() if i in LABELS and j in LABELS))
HEAVY = {1, 2, 3, 4, 5, 6, 7, 9}
PAIRS = tuple((i, j) for i in range(N) for j in range(i, N))
IDENTITY = tuple(tuple(F(i == j) for j in range(N)) for i in range(N))
ONES = (F(1),) * N
ZERO = (F(0),) * N
MASKS = [m for m in range(1 << N)
         if all(not ((m >> i & 1) and (m >> j & 1)) for i, j in EDGES)
         and all((m >> k & 1) or any(
             ((i == k and m >> j & 1) or (j == k and m >> i & 1))
             for i, j in EDGES) for k in range(N))]
assert N == 13 and len(EDGES) == 28 and len(MASKS) == 20


def bitrow(mask):
    return tuple(F(mask >> i & 1) for i in range(N))


def balanced(parts):
    parts = list(parts)
    if not parts:
        return '0'
    if len(parts) == 1:
        return parts[0]
    k = len(parts) // 2
    return '(' + balanced(parts[:k]) + ' + ' + balanced(parts[k:]) + ')'


def rational(q):
    q = F(q)
    if q.denominator == 1:
        return str(q.numerator) if q >= 0 else '(' + str(q.numerator) + ')'
    return f'({q.numerator} / {q.denominator} : ℝ)'


def scaled(q, expression):
    q = F(q)
    if not q:
        return None
    if q == 1:
        return expression
    if q == -1:
        return f'(-({expression}))'
    return f'{rational(q)} * ({expression})'


def linear(a):
    return balanced(s for i, q in enumerate(a) if (s := scaled(q, f'w {i}')))


def product(a, b):
    return tuple(a[i] * b[j] if i == j else a[i] * b[j] + a[j] * b[i]
                 for i, j in PAIRS)


def witness_energy(mask, pivot):
    bits = bitrow(mask)
    forms = [IDENTITY[i] if bits[i] else ZERO for i in range(N)]
    forms[pivot] = tuple(F(1, 2) - x for x in bits)
    out = [F(0)] * len(PAIRS)
    for i, j in EDGES:
        out = [v + 2 * c for v, c in zip(out, product(forms[i], forms[j]))]
    return out


def capacity(rows, names, target, threshold, terms):
    """Nonnegative homogeneous decomposition, including exact coordinate slack."""
    coeff = [F(0)] * N
    value = F(0)
    pieces = []
    for idx, qtext in terms:
        q = F(qtext)
        if idx == 0:
            a, b = ONES, F(1)
        else:
            assert q >= 0
            a, b = rows[idx - 1]
            if (s := scaled(q, names[N + idx - 1])):
                pieces.append(s)
        value += q * b
        coeff = [x + q * y for x, y in zip(coeff, a)]
    slack = [x - y for x, y in zip(target, coeff)]
    assert all(x >= 0 for x in slack) and value >= threshold
    pieces += [s for i, q in enumerate(slack) if (s := scaled(q, f'w {i}'))]
    if (s := scaled(value - threshold, 'mass w')):
        pieces.append(s)
    return balanced(pieces)


HEADER = '''/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0
'''


def mark_implicit_leaf_premises(source):
    """Retain the complete facet context, marking intentionally implicit names.

    Positivity searches the local context without naming each premise. A leaf
    need not use every facet, although positional dispatch supplies all of them.
    Prefix only names absent from the proof text; never change a premise type
    or an explicitly referenced identifier.
    """
    signature, separator, body = source.partition(' : Good w := by\n')
    assert separator, 'expected the generated leaf theorem boundary'
    for name in re.findall(r'^\s+\((h\d+) : 0 ≤ ', signature, re.MULTILINE):
        if not re.search(r'\b' + re.escape(name) + r'\b', body):
            signature = re.sub(r'\b' + re.escape(name) + r'\b', '_' + name, signature)
    return signature + separator + body


def generate(packet, out):
    alpha = F(packet['alpha'])
    assert F(71, 200) < alpha <= F(2, 5), 'require a genuinely new threshold'
    assert packet['orientation'] == [], 'no unapproved ordering assumptions'
    base = [(tuple(-x for x in bitrow(m)), -alpha) for m in MASKS]
    base.append((tuple(F(v in HEAVY) for v in LABELS), F(1, 2)))
    cuts, leaves = [], []

    def scan(node, rows, names):
        if node[0] == 'r':
            ident = len(leaves)
            leaves.append((ident, node[1], rows, names))
            return ('leaf', ident)
        assert node[0] == 'b' and len(node) == 5
        a = tuple(map(F, node[1])); b = F(node[2]); ident = len(cuts)
        cuts.append((a, b))
        ge = scan(node[3], rows + [(a, b)], names + [f'cut{ident} w'])
        le = scan(node[4], rows + [(tuple(-x for x in a), -b)],
                  names + [f'(-(cut{ident} w))'])
        return ('branch', ident, ge, le)

    base_names = [f'w {i}' for i in range(N)] + [f'f{i} w' for i in range(len(base))]
    tree = scan(packet['tree'], base, base_names)
    defs = ['import Mathlib', HEADER, 'open scoped BigOperators',
            'abbrev W := Fin 13 → ℝ',
            'def mass (w : W) : ℝ := ' + balanced(f'w {i}' for i in range(N)),
            'def energy (w : W) : ℝ := 2 * ' + balanced(f'w {i} * w {j}' for i, j in EDGES),
            'def Good (w : W) : Prop := ∃ t : W, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧\n'
            '  mass t = mass w / 2 ∧ energy t ≤ (mass w)^2 / 25',
            'def alpha : ℝ := ' + rational(alpha)]
    for k, (a, b) in enumerate(base):
        # Canonical certificate normal a.w-b*mass, kept exactly homogeneous.
        defs.append(f'def f{k} (w : W) : ℝ := ({linear(a)}) - {rational(b)} * mass w')
    for k, (a, b) in enumerate(cuts):
        defs.append(f'def cut{k} (w : W) : ℝ := ({linear(a)}) - {rational(b)} * mass w')
    defs += ['end E128Session82f0', '']
    files = {'D1Definitions.lean': '\n\n'.join(defs)}
    unfold = ['mass', 'energy'] + [f'f{k}' for k in range(len(base))] + [f'cut{k}' for k in range(len(cuts))]
    normal_args = [f'h{i}' for i in range(N, N + len(base))]

    for ident, proof, rows, names in leaves:
        terms, halves = proof
        tag = f'{ident:03d}'
        takes = [f'take{tag}_{i}' for i in range(len(halves))]
        lines = ['import E128Session82f0.D1Definitions', HEADER]
        for name, (mask, pivot, _, _, _) in zip(takes, halves):
            bits = bitrow(mask)
            rem = 'mass w / 2 - ' + linear(bits)
            vals = [rem if i == pivot else (f'w {i}' if bits[i] else '0') for i in range(N)]
            lines.append(f'def {name} (w : W) : W := fun i => match i.val with')
            lines += [f'  | {i} => {vals[i]}' for i in range(N - 1)] + [f'  | _ => {vals[-1]}', '']
        lines.append(f'theorem cell{tag} (w : W) (hw : ∀ i, 0 ≤ w i)')
        lines += [f'    (h{i} : 0 ≤ {names[i]})' for i in range(N, len(names))]
        lines[-1] += ' : Good w := by'
        lines += [f'  have h{i} : 0 ≤ w {i} := hw _' for i in range(N)]
        lines += ['  have hm0 : 0 ≤ mass w := by unfold mass; positivity']
        for k, (mask, pivot, weight, lo, hi) in enumerate(halves):
            bits = bitrow(mask); rem = 'mass w / 2 - ' + linear(bits)
            lower = capacity(rows, names, tuple(-x for x in bits), -F(1, 2), lo)
            upper = capacity(rows, names, tuple(x + IDENTITY[pivot][i] for i, x in enumerate(bits)), F(1, 2), hi)
            for label, expression, decomposed in [('lo', rem, lower), ('hi', f'w {pivot} - ({rem})', upper)]:
                lines += [f'  have {label}{k} : 0 ≤ {expression} := by',
                          '    calc', f'      0 ≤ {decomposed} := by positivity',
                          '      _ = _ := by', '        norm_num [' + ', '.join(unfold) + '] ; ring']
            lines += [f'  have cap{k} : ∀ i, 0 ≤ {takes[k]} w i ∧ {takes[k]} w i ≤ w i := by',
                      '    intro i', '    fin_cases i']
            for i in range(N):
                lines.append('    · exact ' + (f'⟨lo{k}, sub_nonneg.mp hi{k}⟩' if i == pivot
                             else '⟨hw _, le_rfl⟩' if bits[i] else '⟨le_rfl, hw _⟩'))
            lines += [f'  have mass{k} : mass ({takes[k]} w) = mass w / 2 := by',
                      f'    norm_num [mass, {takes[k]}] ; ring']
        normals = list(IDENTITY) + [tuple(x - b for x in a) for a, b in rows]
        remain = [q / 25 for q in product(ONES, ONES)]
        positive = []
        for i, j, qtext in terms:
            q = F(qtext); assert q >= 0
            positive.append(scaled(q, f'({names[i]}) * ({names[j]})'))
            remain = [v - q * x for v, x in zip(remain, product(normals[i], normals[j]))]
        assert sum(F(h[2]) for h in halves) == 1
        for mask, pivot, qtext, _, _ in halves:
            q = F(qtext); assert q > 0
            remain = [v - q * x for v, x in zip(remain, witness_energy(mask, pivot))]
        assert all(q >= 0 for q in remain)
        positive += [scaled(q, f'w {i} * w {j}') for (i, j), q in zip(PAIRS, remain) if q]
        mixture = balanced(scaled(F(h[2]), f'energy ({name} w)') for h, name in zip(halves, takes))
        lines += [f'  have average : 0 ≤ (mass w)^2 / 25 - {mixture} := by',
                  '    calc', f'      0 ≤ {balanced(x for x in positive if x)} := by positivity',
                  '      _ = _ := by', '        norm_num [' + ', '.join(unfold + takes) + '] ; ring',
                  '  by_contra fail']
        for k, name in enumerate(takes):
            lines += [f'  have bad{k} : (mass w)^2 / 25 < energy ({name} w) :=',
                      f'    lt_of_not_ge (fun h => fail ⟨_, cap{k}, mass{k}, h⟩)']
        lines += ['  linarith only [average, ' + ', '.join(f'bad{k}' for k in range(len(takes))) + ']',
                  f'#print axioms cell{tag}', 'end E128Session82f0', '']
        files[f'D1Cell{tag}.lean'] = mark_implicit_leaf_premises('\n'.join(lines))

    lines = [f'import E128Session82f0.D1Cell{i:03d}' for i in range(len(leaves))] + [HEADER]
    lines += ['theorem certified_sparse (w : W) (hw : ∀ i, 0 ≤ w i)']
    lines += [f'    (h{i} : 0 ≤ {base_names[i]})' for i in range(N, len(base_names))]
    lines[-1] += ' : Good w := by'

    def dispatch(node, indent, arguments):
        pad = ' ' * indent
        if node[0] == 'leaf':
            return [pad + f'exact cell{node[1]:03d} w hw ' + ' '.join(normal_args + arguments)]
        _, cut, ge, le = node
        h = f'hcut{cut}'
        ge_lines = dispatch(ge, indent + 2, arguments + [h])
        le_lines = dispatch(le, indent + 2, arguments + [f'(neg_nonneg.mpr (le_of_not_ge {h}))'])
        ge_lines[0] = pad + '· ' + ge_lines[0].lstrip()
        le_lines[0] = pad + '· ' + le_lines[0].lstrip()
        return [pad + f'by_cases {h} : 0 ≤ cut{cut} w'] + ge_lines + le_lines

    lines += dispatch(tree, 2, []) + ['#print axioms certified_sparse', 'end E128Session82f0', '']
    files['D1Certificate.lean'] = '\n'.join(lines)
    files['D1Bind.lean'] = binding(alpha)
    out.mkdir(parents=True, exist_ok=True)
    manifest = []
    for name, source in files.items():
        f = out / name
        f.write_text(source)
        raw = f.read_bytes()
        manifest.append({'module': 'E128Session82f0.' + name[:-5], 'filename': name,
                         'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()})
    return {'alpha': str(alpha), 'leaves': len(leaves), 'branch_nodes': len(cuts),
            'independent_masks': MASKS, 'edges_indexed': EDGES, 'labels': LABELS,
            'modules': manifest, 'total_lean_bytes': sum(m['bytes'] for m in manifest)}


def binding(alpha):
    donor_labels = list(range(13)) + [14]
    donor_edges = sorted((donor_labels.index(i), donor_labels.index(j))
                         for i, j in DONOR.vega_edges() if i in donor_labels and j in donor_labels)
    adjacency = [sum(1 << j for j in range(14) if (min(i, j), max(i, j)) in donor_edges)
                 for i in range(14)]
    masks14 = [m << 1 for m in MASKS]
    ind = [linear(bitrow(m)) for m in MASKS]
    heavy_sum = balanced(f'w {v}' for v in sorted(HEAVY))
    vals = ['0'] + [f't {i}' for i in range(N)]
    lines = ['import VegaDonors', 'import E128Session82f0.D1Certificate', HEADER,
             'open W9061604VegaDonors', 'open scoped BigOperators',
             '/-- The extra domain hypothesis is explicit: SparseOn itself has bound 2/5. -/',
             'def independentBound (a : ℝ) (w : X → ℝ) : Prop :=',
             '  ∀ s : X → Bool, (∀ i j, s i = true → s j = true → ¬ donorRel true i j) →',
             '    (∑ i, if s i then w i else 0) ≤ a',
             'def alternateHeavyDomain (w : X → ℝ) : Prop :=',
             '  ImageRegion (3 : Fin 4) w ∧ independentBound alpha w',
             'private def pick (w : X → ℝ) : W := fun i => w i.succ',
             'private def insert (t : W) (j : X) : ℝ := match j.val with']
    lines += [f'  | {i} => {vals[i]}' for i in range(13)] + [f'  | _ => {vals[-1]}']
    lines += ['private def iset (r : Fin 20) (j : X) : Bool :=',
              '  ((#[' + ', '.join(map(str, masks14)) + '] : Array Nat)[r.val]!).testBit j.val',
              'private theorem iset_independent : ∀ (r : Fin 20) (i j : X),',
              '    iset r i = true → iset r j = true → ¬ donorRel true i j := by decide +kernel',
              'private def indmass (r : Fin 20) (w : W) : ℝ := match r.val with']
    lines += [f'  | {i} => {ind[i]}' for i in range(19)] + [f'  | _ => {ind[-1]}']
    lines += ['private theorem indmass_eq (r : Fin 20) (w : X → ℝ) :',
              '    (∑ j, if iset r j then w j else 0) = indmass r (pick w) := by',
              '  fin_cases r <;> norm_num [Fin.sum_univ_succ, Fin.succ, iset, indmass, pick, Nat.testBit_eq_decide_div_mod_eq] <;> ring',
              'private def origHeavy (j : X) : Bool := (766 : Nat).testBit j.val',
              'private theorem seleq : ∀ j : X, selected (3 : Fin 4) j = origHeavy j := by decide +kernel',
              f'private theorem heavy_mass (w : X → ℝ) : (∑ j, if selected (3 : Fin 4) j then w j else 0) = {heavy_sum} := by',
              '  simp_rw [seleq]',
              '  norm_num [Fin.sum_univ_succ, Fin.succ, origHeavy, Nat.testBit_eq_decide_div_mod_eq] ; ring1!',
              'private theorem mass_pick (w : X → ℝ) (hn : (∑ j, w j) = 1)',
              '    (hz : ∀ j : X, occupied (3 : Fin 4) j = false → w j = 0) : mass (pick w) = 1 := by',
              '  have z0 : w 0 = 0 := hz _ (by decide +kernel)',
              '  have h : (∑ j, w j) = w 0 + mass (pick w) := by',
              '    norm_num [Fin.sum_univ_succ, Fin.succ, mass, pick] ; ring',
              '  linarith only [hn, z0, h]',
              'private theorem mass_insert (t : W) : (∑ j, insert t j) = mass t := by',
              '  norm_num [Fin.sum_univ_succ, Fin.succ, insert, mass] ; ring',
              'private theorem cap_insert (w : X → ℝ) (hw : ∀ j, 0 ≤ w j) (t : W)',
              '    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ pick w i) : ∀ j, 0 ≤ insert t j ∧ insert t j ≤ w j := by',
              '  intro j', '  fin_cases j', '  · exact ⟨le_rfl, hw _⟩']
    lines += [f'  · exact ht {i}' for i in range(N)]
    lines += ['private def adjB (i j : X) : Bool :=',
              '  ((#[' + ', '.join(map(str, adjacency)) + '] : Array Nat)[i.val]!).testBit j.val',
              'private theorem adj_iff : ∀ i j : X, donorRel true i j ↔ adjB i j = true := by decide +kernel',
              'private theorem energy14 (t : X → ℝ) : W160Interpolation.edge (donorRel true) t t =',
              '    2 * ' + balanced(f't {i} * t {j}' for i, j in donor_edges) + ' := by',
              '  unfold W160Interpolation.edge', '  simp_rw [adj_iff]',
              '  norm_num [Fin.sum_univ_succ, Fin.succ, adjB, Nat.testBit_eq_decide_div_mod_eq] ; ring1!',
              'private theorem energy_insert (t : W) :',
              '    W160Interpolation.edge (donorRel true) (insert t) (insert t) = energy t := by',
              '  rw [energy14]', '  norm_num [insert, energy] ; ring',
              '/-- A new conditional donor interval. The unrestricted 2/5 obligation remains open. -/',
              'theorem alternateHeavySparse : SparseOn true alternateHeavyDomain := by',
              '  intro w hw hn _ dom',
              '  have hm := mass_pick w hn dom.1.2',
              '  have ip (r : Fin 20) : indmass r (pick w) ≤ alpha := by',
              '    rw [← indmass_eq]', '    exact dom.2 _ (iset_independent r)']
    for k in range(20):
        lines += [f'  have h{N+k} : 0 ≤ f{k} (pick w) := by',
                  f'    have hi := ip ({k} : Fin 20)', '    dsimp [indmass] at hi',
                  f'    unfold f{k}', '    rw [hm]', '    norm_num [alpha] at hi ⊢',
                  '    linarith only [hi]']
    lines += [f'  have h{N+20} : 0 ≤ f20 (pick w) := by',
              f'    have hh : (1/2 : ℝ) < {heavy_sum} := by',
              '      simpa only [Heavy, heavy_mass] using dom.1.1',
              '    unfold f20', '    rw [hm]', '    dsimp [pick]', '    linarith only [hh]',
              '  obtain ⟨t, ht, tm, te⟩ := certified_sparse (pick w) (fun i => hw _) ' + ' '.join(f'h{i}' for i in range(N, N+21)),
              '  refine ⟨insert t, cap_insert w hw t ht, ?_, ?_⟩',
              '  · rw [mass_insert, tm, hm]', '  · rw [energy_insert]',
              '    simpa [hm] using te',
              '#print axioms alternateHeavySparse', 'end E128Session82f0', '']
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--receipt', required=True, type=Path)
    args = parser.parse_args()
    raw = args.certificate.read_bytes()
    packet = json.loads(raw)
    command = [sys.executable, str(INPUTS/'verify_rlt.py'), '--mask', '24574',
               '--heavy', '1,2,3,4,5,6,7,9', '--alpha', packet['alpha'],
               '--certificate', str(args.certificate.resolve())]
    check = subprocess.run(command, capture_output=True)
    if check.returncode:
        sys.stderr.buffer.write(check.stderr)
        raise SystemExit(check.returncode)
    report = generate(packet, args.output)
    report.update(certificate_path=str(args.certificate.resolve()),
                  certificate_sha256=hashlib.sha256(raw).hexdigest(),
                  generator_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  original_verifier_sha256=hashlib.sha256((INPUTS/'verify_rlt.py').read_bytes()).hexdigest(),
                  exact_rational_replay=json.loads(check.stdout),
                  status='GENERATED_NOT_YET_COMPILED',
                  source_pin='cab699ae1168696a0bef6ff3be234429737df6b2')
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
