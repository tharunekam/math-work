"""Repair the actual six-module catalog diagnostics after the prior W100 port."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
jet = root / 'JetAlgebra.lean'
source = jet.read_text()
derivatives = {
    'hasDerivAt_secondJet': """  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ 1 / 8 - (1 / 2) * (s - 1 / 2) ^ 2)
      (-(t - 1 / 2)) t := by
    apply (((hs.pow 2).const_mul (1 / 2)).const_sub (1 / 8)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (K c h h)""",
    'hasDerivAt_thirdJet': """  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 6 - (s - 1 / 2) / 24)
      ((t - 1 / 2) ^ 2 / 2 - 1 / 24) t := by
    apply (((hs.pow 3).div_const 6).sub (hs.div_const 24)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (cubicJetVector c J h)""",
    'hasDerivAt_thirdJetVelocity': """  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2 - 1 / 24)
      (t - 1 / 2) t := by
    apply (((hs.pow 2).div_const 2).sub_const (1 / 24)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (cubicJetVector c J h)"""
}
for name, body in derivatives.items():
    first = source.index('theorem '+name+' (')
    start = source.index(' := by\n',first) + len(' := by\n')
    finish = source.index('\n\ntheorem ',start)
    old = source[start:finish]
    if 'convert ' not in old or 'ext <;> simp' not in old:
        raise ValueError(name)
    source = source[:start]+body+source[finish:]
jet.write_text(source)
# A doc comment belongs to the declaration, below its local option wrappers.
pattern = re.compile(r'(/--(?:(?!-/)[\s\S])*?-/\n)((?:set_option (?:maxHeartbeats|maxRecDepth|synthInstance\.maxHeartbeats) [0-9]+ in\n)+)(?=(?:private )?(?:theorem|lemma) )')
for name in ['JetAlgebra', 'SpatialProlongation']:
    path = root / (name+'.lean')
    before = path.read_text()
    after, count = pattern.subn(r'\2\1',before)
    if count!=1:
        raise ValueError(f'{name}: expected one misplaced docstring, found {count}')
    path.write_text(after)
