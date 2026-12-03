"""Independent source audit. Reads the submitted Lean bytes, never the author generator."""
from pathlib import Path
import hashlib
import json
import re
import shutil
from collections import Counter

ROOT = Path('/workspace/scratch/83720da5f220/rolling/a303543')
OUT = ROOT / 'review'
PROOF = ROOT / 'oeis-a303543.R1.H1.lean'
EXPECTED_SHA = 'd7ba19286c061a51e5ef22f2a5d39023e72de7ec9dd1810bfadb2e23435dead5'
EXPECTED_BLOB = '8cc64ba264829e65469624e8b5dd7094ba849a9f'
raw = PROOF.read_bytes()
sha = hashlib.sha256(raw).hexdigest()
blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
assert len(raw) == 21594 and sha == EXPECTED_SHA and blob == EXPECTED_BLOB
text = raw.decode('utf-8')
assert '/-' not in text and '-/' not in text
code = '\n'.join(line.split('--', 1)[0].rstrip() for line in text.splitlines())
code = '\n'.join(line for line in code.splitlines() if line.strip()) + '\n'
prefix = '''import OMAReductions.R_oeis_a303543_R1
import Mathlib
private theorem a303543_catalan_4 : catalan 4 = 14 :=
  (catalan_eq_centralBinom_div 4).trans (by decide +kernel)
private theorem a303543_catalan_5 : catalan 5 = 42 :=
  (catalan_eq_centralBinom_div 5).trans (by decide +kernel)
theorem OMA.solution : OMA.R_oeis_a303543_R1.H1 := by
  intro n hn
  interval_cases n
'''
assert code.startswith(prefix), 'Unexpected imports, declarations, or theorem prefix'
branches = code[len(prefix):].splitlines()
assert len(branches) == 301, len(branches)
assert branches[:2] == ['  · intro h; omega', '  · intro h; omega']
pattern = re.compile(r'  · intro _; exact ⟨([0-9]+), ([0-9]+), ([0-9]+), ([0-9]+), by norm_num \[([A-Za-z0-9_, ]+)\]⟩')
rows = []
for n, line in enumerate(branches):
    if n < 2:
        continue
    match = pattern.fullmatch(line)
    assert match is not None, (n, line)
    a, b, k, m = map(int, match.groups()[:4])
    rows.append({'n': n, 'a': a, 'b': b, 'k': k, 'm': m,
                 'rewrite_lemmas': match.group(5).split(', ')})
assert [r['n'] for r in rows] == list(range(2, 301))

# Independent recurrence: C(0)=1; C(t+1)=sum(C(i)*C(t-i), i=0..t).
# Deliberately does not use factorials, binomial coefficients, or author's data.
max_index = max(max(r['k'], r['m']) for r in rows)
catalans = [1]
for t in range(max_index):
    catalans.append(sum(catalans[i] * catalans[t-i] for i in range(t+1)))
assert catalans == [1, 1, 2, 5, 14, 42]
lemma_for = {1: 'catalan_one', 2: 'catalan_two', 3: 'catalan_three',
             4: 'a303543_catalan_4', 5: 'a303543_catalan_5'}
for row in rows:
    n, a, b, k, m = (row[key] for key in ('n','a','b','k','m'))
    assert a >= 0 and b >= 0 and k > 0 and m > 0, row
    lhs = a*a + b*b + catalans[k] + catalans[m]
    assert lhs == n, (row, lhs)
    assert set(row['rewrite_lemmas']) == {lemma_for[k], lemma_for[m]}, row
    assert len(row['rewrite_lemmas']) == len(set(row['rewrite_lemmas'])), row
    row.update({'catalan_k': catalans[k], 'catalan_m': catalans[m], 'lhs': lhs,
                'equation_pass': True, 'positive_indices_pass': True})

assert re.findall(r'^(?:private )?theorem ([\w.]+)', code, re.M) == [
    'a303543_catalan_4', 'a303543_catalan_5', 'OMA.solution']
assert len(re.findall(r'\bOMA\.(?:solution|disproof)\b', code)) == 1
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|macro|syntax|elab|run_tac|set_option)\b|\.main\b', code)

source_ids = {
    'reductions/oeis-a303543.R1.lean': '377e404bf71b6534defb898e76533f9f99d77e8c',
    'statements/oeis-a303543.lean': '404f30346a3034207b9e91ee8c0615b72e4daaae',
}
sources = []
for name, expected in source_ids.items():
    p = OUT / 'sources' / name
    b = p.read_bytes()
    actual = hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
    assert actual == expected, (name, expected, actual)
    sources.append({'path': name, 'ref': '56874291a02b0ae0984d9e390993087dd65f5ea4',
                    'git_blob': actual, 'sha256': hashlib.sha256(b).hexdigest(),
                    'bytes': len(b), 'local_path': str(p),
                    'url': 'https://github.com/tharunekam/open-math-agents/blob/56874291a02b0ae0984d9e390993087dd65f5ea4/' + name})
reduction = (OUT / 'sources/reductions/oeis-a303543.R1.lean').read_text()
assert '''def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (1 < n →
    ∃ a b k m : ℕ, 0 < k ∧ 0 < m ∧ a ^ 2 + b ^ 2 + catalan k + catalan m = n)''' in reduction

OUT.mkdir(parents=True, exist_ok=True)
shutil.copyfile(PROOF, OUT / 'proof.lean')
independent_bytes = (json.dumps(rows, indent=2, ensure_ascii=False) + '\n').encode()
(OUT / 'independent_witnesses.json').write_bytes(independent_bytes)
(OUT / 'SOURCE_MANIFEST.json').write_text(json.dumps(sources, indent=2) + '\n')
result = {
    'status': 'PASS_INDEPENDENT_SOURCE_AND_INTEGER_AUDIT_KERNEL_CHECK_PENDING',
    'target': 'OMA.R_oeis_a303543_R1.H1', 'theorem': 'OMA.solution',
    'proof_path': str(PROOF), 'proof_sha256': sha, 'proof_git_blob': blob,
    'proof_bytes': len(raw), 'base_ref': '56874291a02b0ae0984d9e390993087dd65f5ea4',
    'branch_count': len(branches), 'vacuous_branches': [0, 1],
    'witness_count': len(rows), 'witness_n_range_inclusive': [2, 300],
    'independent_catalan_method': 'C(0)=1; C(t+1)=sum(C(i)*C(t-i) for i=0..t)',
    'catalans': catalans, 'all_equations_pass': True, 'all_positive_indices_pass': True,
    'rewrite_lemma_lists_match_exact_tuple_indices': True,
    'imports': ['OMAReductions.R_oeis_a303543_R1', 'Mathlib'],
    'declarations': ['private a303543_catalan_4', 'private a303543_catalan_5', 'OMA.solution'],
    'parent_or_reduction_main_invoked': False, 'new_axiom_or_admission_or_native_evaluation': False,
    'max_a': max(r['a'] for r in rows), 'max_b': max(r['b'] for r in rows),
    'max_k': max(r['k'] for r in rows), 'max_m': max(r['m'] for r in rows),
    'zero_square_cases': sum(r['a'] == 0 or r['b'] == 0 for r in rows),
    'catalan4_cases': [r['n'] for r in rows if 4 in (r['k'], r['m'])],
    'catalan5_cases': [r['n'] for r in rows if 5 in (r['k'], r['m'])],
    'index_pair_counts': {str(k): v for k,v in sorted(Counter((r['k'],r['m']) for r in rows).items())},
    'original_ordering_also_satisfied': all(r['a'] <= r['b'] and r['k'] <= r['m'] for r in rows),
    'independent_witnesses_sha256': hashlib.sha256(independent_bytes).hexdigest(),
    'author_generator_or_witness_data_read': False,
    'kernel_checked': False, 'remote_mutations': False,
    'scope': 'H1 finite range n<=300 only; H2 n>300 and unrestricted parent not established',
}
(OUT / 'INTEGER_REVIEW.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
