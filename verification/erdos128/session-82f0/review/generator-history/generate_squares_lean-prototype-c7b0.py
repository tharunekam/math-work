"""Generate a conditional q-leaf prototype, without altering the r generator.

Original graph, certificate method and homogeneous translation: W9061604,
W160, W17, @AmfixXx, @sanchan, and the attributed generate_lean.py.
Explicit-square extension: session sess-20261211-2255-82f0.

This emits Definitions/Cell only. It deliberately emits no whole-tree theorem
or donor binding from one leaf. The selected leaf retains every branch premise.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse
import hashlib
import importlib.util
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE_PATH = HERE / 'generate_lean.py'
BASE_SHA256 = '0b93af004e263fee48442ff6704c644cb7b938601f4b6198dfeb73fde6265ee7'
assert hashlib.sha256(BASE_PATH.read_bytes()).hexdigest() == BASE_SHA256
SPEC = importlib.util.spec_from_file_location('attributed_r_generator', BASE_PATH)
B = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(B)


def sum_nonneg(proofs):
    """Match the exact balanced association used by B.balanced."""
    if not proofs:
        return '(le_refl (0 : ℝ))'
    if len(proofs) == 1:
        return proofs[0]
    k = len(proofs) // 2
    return f'(add_nonneg {sum_nonneg(proofs[:k])} {sum_nonneg(proofs[k:])})'


def weighted_nonneg(q, proof):
    assert q > 0
    return proof if q == 1 else f'(mul_nonneg (by norm_num) {proof})'


def leaf_records(packet):
    """Return each leaf with its actual signed ancestor rows, in DFS order."""
    out = []

    def walk(node, path):
        if node[0] in ('r', 'q'):
            assert len(node) == 2
            if node[0] == 'r':
                terms, halves = node[1]
                squares = []
            else:
                terms, halves, squares = node[1]
            out.append((node[0], terms, halves, squares, path))
            return
        assert node[0] == 'b' and len(node) == 5
        assert len(node[1]) == B.N and all(type(x) is int for x in node[1])
        a, b = tuple(map(F, node[1])), F(node[2])
        walk(node[3], path + [(a, b)])
        walk(node[4], path + [(tuple(-x for x in a), -b)])

    walk(packet['tree'], [])
    return out


def generate_prototype(packet, output_dir, leaf_index=3,
                       namespace='E128Session82f0.QPrototype'):
    """Generate one real conditional cell theorem, using exact q coefficients.

    This callable checks the selected leaf's decomposition itself. The CLI also
    replays the complete input with the independently reviewed q verifier.
    """
    alpha = F(packet['alpha'])
    assert F(71, 200) < alpha <= F(2, 5) and packet['orientation'] == []
    assert namespace == 'E128Session82f0.QPrototype', 'prototype namespace is isolated'
    records = leaf_records(packet)
    tag, terms, halves, squares, path = records[leaf_index]
    assert tag == 'q' and squares, 'select a q leaf exercising nonzero square terms'
    base = [(tuple(-x for x in B.bitrow(m)), -alpha) for m in B.MASKS]
    base.append((tuple(F(v in B.HEAVY) for v in B.LABELS), F(1, 2)))
    rows = base + path
    names = ([f'w {i}' for i in range(B.N)]
             + [f'f{i} w' for i in range(len(base))]
             + [f'path{i} w' for i in range(len(path))])
    header = B.HEADER.replace('namespace E128Session82f0', f'namespace {namespace}')
    header = ('/- This prototype proves only the selected cell, with all actual '
              'branch hypotheses. No full-domain binding is emitted. -/\n') + header
    definitions = ['import Mathlib', header, 'open scoped BigOperators',
                   'abbrev W := Fin 13 → ℝ',
                   'def mass (w : W) : ℝ := ' + B.balanced(f'w {i}' for i in range(B.N)),
                   'def energy (w : W) : ℝ := 2 * ' + B.balanced(
                       f'w {i} * w {j}' for i, j in B.EDGES),
                   'def Good (w : W) : Prop := ∃ t : W, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧\n'
                   '  mass t = mass w / 2 ∧ energy t ≤ (mass w)^2 / 25',
                   'def alpha : ℝ := ' + B.rational(alpha)]
    for prefix, group in [('f', base), ('path', path)]:
        for k, (a, b) in enumerate(group):
            definitions.append(f'def {prefix}{k} (w : W) : ℝ := '
                               f'({B.linear(a)}) - {B.rational(b)} * mass w')
    definitions += [f'end {namespace}', '']
    unfold = (['mass', 'energy'] + [f'f{i}' for i in range(len(base))]
              + [f'path{i}' for i in range(len(path))])
    takes = [f'take{i}' for i in range(len(halves))]
    lines = [f'import {namespace}.Definitions', header]
    for name, (mask, pivot, _, _, _) in zip(takes, halves):
        bits = B.bitrow(mask)
        rem = 'mass w / 2 - ' + B.linear(bits)
        vals = [rem if i == pivot else (f'w {i}' if bits[i] else '0') for i in range(B.N)]
        lines.append(f'def {name} (w : W) : W := fun i => match i.val with')
        lines += [f'  | {i} => {vals[i]}' for i in range(B.N-1)] + [f'  | _ => {vals[-1]}', '']
    lines += ['theorem cell (w : W) (hw : ∀ i, 0 ≤ w i)']
    lines += [f'    (h{i} : 0 ≤ {names[i]})' for i in range(B.N, len(names))]
    lines[-1] += ' : Good w := by'
    lines += [f'  have h{i} : 0 ≤ w {i} := hw _' for i in range(B.N)]
    lines += ['  have hm0 : 0 ≤ mass w := by unfold mass; positivity']
    for k, (mask, pivot, _, lo, hi) in enumerate(halves):
        bits = B.bitrow(mask)
        rem = 'mass w / 2 - ' + B.linear(bits)
        lower = B.capacity(rows, names, tuple(-x for x in bits), -F(1, 2), lo)
        upper = B.capacity(rows, names,
                           tuple(x + B.IDENTITY[pivot][i] for i, x in enumerate(bits)), F(1, 2), hi)
        for label, expression, decomposed in [('lo', rem, lower), ('hi', f'w {pivot} - ({rem})', upper)]:
            lines += [f'  have {label}{k} : 0 ≤ {expression} := by', '    calc',
                      f'      0 ≤ {decomposed} := by positivity', '      _ = _ := by',
                      '        norm_num [' + ', '.join(unfold) + ']; ring']
        lines += [f'  have cap{k} : ∀ i, 0 ≤ {takes[k]} w i ∧ {takes[k]} w i ≤ w i := by',
                  '    intro i', '    fin_cases i']
        for i in range(B.N):
            lines.append('    · exact ' + (f'⟨lo{k}, sub_nonneg.mp hi{k}⟩' if i == pivot
                         else '⟨hw _, le_rfl⟩' if bits[i] else '⟨le_rfl, hw _⟩'))
        lines += [f'  have mass{k} : mass ({takes[k]} w) = mass w / 2 := by',
                  f'    norm_num [mass, {takes[k]}]; ring']

    normals = list(B.IDENTITY) + [tuple(x-b for x in a) for a, b in rows]
    remain = [q/25 for q in B.product(B.ONES, B.ONES)]
    positive, positivity_proofs = [], []
    for i, j, text in terms:
        q = F(text)
        assert 0 <= i <= j < len(normals) and q >= 0
        if q:
            positive.append(B.scaled(q, f'({names[i]}) * ({names[j]})'))
            positivity_proofs.append(weighted_nonneg(q, f'(mul_nonneg h{i} h{j})'))
        remain = [v-q*x for v, x in zip(remain, B.product(normals[i], normals[j]))]

    # Crucial boundary: c is arbitrary signed integer data, NOT a new facet.
    # Capacity rows/names/hypotheses above remain completely unchanged.
    nonzero_squares = 0
    for k, (normal, text) in enumerate(squares):
        assert len(normal) == B.N and all(type(x) is int for x in normal)
        c, q = tuple(map(F, normal)), F(text)
        assert q >= 0
        remain = [v-q*x for v, x in zip(remain, B.product(c, c))]
        if q:
            nonzero_squares += 1
            expression = B.scaled(q, f'({B.linear(c)}) ^ 2')
            proof = '(sq_nonneg _)' if q == 1 else '(mul_nonneg (by norm_num) (sq_nonneg _))'
            lines += [f'  have square{k} : 0 ≤ {expression} := by', f'    exact {proof}']
            positive.append(expression)
            positivity_proofs.append(f'square{k}')

    assert sum(F(h[2]) for h in halves) == 1
    for mask, pivot, text, _, _ in halves:
        q = F(text)
        assert q > 0
        remain = [v-q*x for v, x in zip(remain, B.witness_energy(mask, pivot))]
    assert all(q >= 0 for q in remain)
    for (i, j), q in zip(B.PAIRS, remain):
        if q:
            positive.append(B.scaled(q, f'w {i} * w {j}'))
            positivity_proofs.append(weighted_nonneg(q, f'(mul_nonneg h{i} h{j})'))
    mixture = B.balanced(B.scaled(F(h[2]), f'energy ({name} w)') for h, name in zip(halves, takes))
    lines += [f'  have average : 0 ≤ (mass w)^2 / 25 - {mixture} := by', '    calc',
              f'      0 ≤ {B.balanced(positive)} := by',
              f'        exact {sum_nonneg(positivity_proofs)}', '      _ = _ := by',
              '        norm_num [' + ', '.join(unfold + takes) + ']; ring', '  by_contra fail']
    for k, name in enumerate(takes):
        lines += [f'  have bad{k} : (mass w)^2 / 25 < energy ({name} w) :=',
                  f'    lt_of_not_ge (fun h => fail ⟨_, cap{k}, mass{k}, h⟩)']
    lines += ['  linarith only [average, ' + ', '.join(f'bad{k}' for k in range(len(takes))) + ']',
              '#print axioms cell', f'end {namespace}', '']
    files = {'Definitions.lean': '\n\n'.join(definitions), 'Cell.lean': '\n'.join(lines)}
    output_dir.mkdir(parents=True, exist_ok=True)
    manifest = []
    for name, source in files.items():
        raw = source.encode('utf-8')
        (output_dir / name).write_bytes(raw)
        manifest.append({'filename': name, 'module': namespace + '.' + name[:-5],
                         'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()})
    return {'status': 'GENERATED_NOT_YET_COMPILED', 'alpha': str(alpha),
            'selected_leaf_index': leaf_index, 'selected_leaf_tag': tag,
            'actual_branch_hypotheses': [[list(map(int, a)), str(b)] for a, b in path],
            'facet_products': len(terms), 'halves': len(halves), 'squares': len(squares),
            'nonzero_squares': nonzero_squares,
            'coefficient_residual_nonnegative': True,
            'new_linear_square_assumptions': 0, 'whole_domain_binding_emitted': False,
            'exported_theorem': namespace + '.cell', 'modules': manifest,
            'base_generator_sha256': BASE_SHA256,
            'base_generator_unchanged': hashlib.sha256(BASE_PATH.read_bytes()).hexdigest() == BASE_SHA256}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--certificate', required=True, type=Path)
    cli.add_argument('--output', required=True, type=Path)
    cli.add_argument('--receipt', required=True, type=Path)
    cli.add_argument('--leaf-index', type=int, default=3)
    args = cli.parse_args()
    raw = args.certificate.read_bytes()
    packet = json.loads(raw)
    checker = HERE / 'review/rational-squares/verify_rlt_squares.py'
    command = [sys.executable, str(checker), '--certificate', str(args.certificate.resolve()),
               '--mask', '24574', '--heavy', '1,2,3,4,5,6,7,9', '--alpha', packet['alpha']]
    verified = subprocess.run(command, capture_output=True)
    if verified.returncode:
        sys.stderr.buffer.write(verified.stderr)
        raise SystemExit(verified.returncode)
    report = generate_prototype(packet, args.output, args.leaf_index)
    report.update(certificate_sha256=hashlib.sha256(raw).hexdigest(),
                  generator_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  exact_checker_sha256=hashlib.sha256(checker.read_bytes()).hexdigest(),
                  exact_checker_exit=verified.returncode,
                  exact_checker_receipt_sha256=hashlib.sha256(verified.stdout).hexdigest(),
                  source_pin='cab699ae1168696a0bef6ff3be234429737df6b2')
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_bytes((json.dumps(report, indent=2)+'\n').encode('utf-8'))
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
