"""Render the genuine eight-pin theorem or a nine-pin child from a replayed finite refutation."""
from pathlib import Path
import hashlib, json, re, sys
from solve_case import PINS, WORKER, TARGET, solve
from GeometryWriter import write_geometry

label, seed = sys.argv[1:3]
case = WORKER / 'cases' / label / seed
receipt = json.loads((case/'receipt.json').read_text())
pins = tuple(tuple(x) for x in receipt['units'])
assert receipt['verdict'] == 'UNSAT_INDEPENDENT_RUP_REPLAY'
assert pins[:len(PINS)] == PINS
assert label in ('root', '0120', '0121')
expected = PINS if label == 'root' else PINS + ((0, 1, 2, label == '0121'),)
assert pins == expected
solve.PINS = pins
solve.geometric_cnf.FIXED = pins
solve.VARS, solve.ROWS = solve.geometric_cnf.instance()
target = TARGET if label == 'root' else TARGET + '.R1.' + ('H1' if label == '0120' else 'H2')
core = case/'geometry.lean'
metrics = write_geometry(case/receipt['file'], pins, target, core)
module, leaf = target.rsplit('.',1)
ns = 'OMA.R_' + module.replace('.', '_')
imports = 'import OMAReductions.R_' + module.replace('.', '_')
geometry = core.read_text()
assert geometry.splitlines()[0] == imports
bridge = (WORKER/'Bridge.lean').read_text()
intro = '  intro hp no5 _ no6 hCenter hMiddle hOuter' + (' hExtra' if label != 'root' else '')
choices = ' | '.join('rfl' for _ in pins)
proof = f"""theorem OMA.solution : {ns}.{leaf} := by
  intro g
  dsimp only
{intro}
  obtain ⟨h0, h1, h2, h3⟩ := hCenter
  obtain ⟨h4, h5⟩ := hMiddle
  obtain ⟨h6, h7⟩ := hOuter
  apply W840Bridge.outcomeToJoined g hp no5 no6
  apply W93Geom.finiteOutcome g hp
  intro u hu
  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with {choices} <;> assumption
"""
source = (geometry+'\n'+bridge+'\n'+proof).encode()
assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b',source)
(case/'candidate.lean').write_bytes(source)
blob = hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()
report = dict(problem=target, path='proofs/'+target+'.lean', source_bytes=len(source),
              sha256=hashlib.sha256(source).hexdigest(), blob=blob, units=pins, case=label,
              seed=seed, cnf_sha256=receipt['input_sha256'], original_registered_target=TARGET,
              within_limit=len(source)<=524288, **metrics)
(case/'candidate.json').write_text(json.dumps(report,indent=2)+'\n')
print(label,seed,len(source),blob,flush=True)
