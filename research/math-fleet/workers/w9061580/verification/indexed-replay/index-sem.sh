set -eu
cd /tmp/w9061580
python3 index.py /workspaces/math-work/research/math-fleet/workers/w9061580/proofs/Erdos*.lean IndexCandidate.lean
python3 - <<'PY'
from pathlib import Path
s=Path('IndexCandidate.lean').read_text()
base=Path('Projection.lean').read_text().split('namespace OMA.E107FiniteBridge')[0]
s=base + 'namespace OMA.E107FiniteBridge' + s.split('namespace OMA.E107FiniteBridge',1)[1]
s=s.replace('(lt_trans ', '(Fin.lt_trans ')
pos=s.index('namespace Fleet107\n\ndef parentDictionary')
Path('IndexSemantics.lean').write_text(s[:pos]+'\n#print axioms Fleet107.target_of_index_result\n')
PY
export PATH="/tmp/w9061580/lean-4.33.1-linux/bin:$PATH"
lean -j1 -s 4096 IndexSemantics.lean >index-semantics.log 2>&1; echo $? >>index-semantics.log