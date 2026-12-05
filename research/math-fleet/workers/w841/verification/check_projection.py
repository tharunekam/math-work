"""Bind the checked arithmetic fragments to the authenticated source repair."""
from pathlib import Path
from hashlib import sha256
import json, re, subprocess, zipfile

here = Path(__file__).resolve().parent
original = here / 'Original.lean'
repaired = here / 'Repaired.lean'
projection = here / 'ArithmeticProjection.lean'
log = here / 'ArithmeticProjection.log'

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

with zipfile.ZipFile(here / 'stock-repair.zip') as bundle:
    expected_original = bundle.read('proof.sha256').decode().split()[0]
    rejected = [json.loads(line) for line in bundle.read('full-diagnostics.jsonl').splitlines()]
assert digest(original) == expected_original
assert [(row['severity'], row['pos']['line']) for row in rejected] == [
    ('error', 1372), ('error', 1408), ('warning', 1403), ('warning', 1407)]
assert digest(repaired) == '715ece0144aeab7bda0f5b57dad59ce1b80809d5f48e5070b035731f66c6c977'
proof = repaired.read_text()
small = projection.read_text()
for line in ['rw [show L+(L+L)+e = 3*L+e by omega]',
             'have ha := Nat.le_mul_of_pos_right p (show 0 < 3*L+e by omega)',
             'have hb := Nat.le_mul_of_pos_left (3*L+e) hp']:
    assert line in proof and line in small, line
assert 'j ≤ Fintype.card (Side L e) := (rightPart U).card_le_univ' in proof
assert '_ = 3*L+e := side_card L e' in proof
assert 'p+(L+(L+L)+e) ≤ 2*c' in small
assert 'p*(L+(L+L)+e)+d+1=c' in small
lint = json.loads((here / 'local-lint.json').read_text())
assert lint['ok'] and not lint['errors'] and lint['target'] == 'OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1'
lines = log.read_text().splitlines()
assert len(lines) == 3 and all(re.fullmatch(r"'EricksonBoundaryRepair\.\w+' (?:does not depend on any axioms|depends on axioms: \[[\w., ]+\])", s) for s in lines), lines
assert not any('sorryAx' in line or 'native' in line for line in lines)
receipt = dict(original_sha256=digest(original), repaired_sha256=digest(repaired), repaired_bytes=repaired.stat().st_size,
               repaired_blob=subprocess.check_output(['git', 'hash-object', str(repaired)], text=True).strip(),
               original_diagnostics=[{'severity':a['severity'], 'line':a['pos']['line']} for a in rejected],
               omitted_unused_simp='side_card at original lines 1403 and 1407',
               scope='Core arithmetic projection; the full Mathlib file requires the separate official stock check.',
               lean_version='4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6)',
               files_sha256={n:digest(here/n) for n in ('ArithmeticProjection.lean','ArithmeticProjection.log','local-lint.json','repair.diff')},
               projection_axioms=lines, lint_ok=lint['ok'])
(here / 'projection-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
