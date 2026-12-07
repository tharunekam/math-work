"""Use the proved subset scan in the existing bounded exponent verifier."""
import hashlib
import json
import sys
from pathlib import Path
p=Path(sys.argv[1])
s=(p/'Paged61.lean').read_text()
def blob(s):
    bs=s.encode()
    return hashlib.sha1(f'blob {len(bs)}\0'.encode()+bs).hexdigest()
assert blob(s)=='6092b16879326a6df120e2dbe0f62380671afe56'
def once(a,b):
    global s
    assert s.count(a)==1, a
    s=s.replace(a,b)
core=(p/'SubsetCore.lean').read_text().split('namespace MathFleet.W406.SubsetCore\n')[1].split('#print axioms sound')[0]
subset='namespace SubsetCore\n'+core+'end SubsetCore\n'+(p/'subset_bridge.lean.inc').read_text()+'\n'
start=s.index('private def upperFailures')
finish=s.index('private abbrev priceProbe',start)
s=s[:start]+subset+s[finish:]
probes=(p/'subset_probes.lean.inc').read_text()
once('private theorem prices_ok (i : ℕ) (checked :\n    (upperFailures (horizon i+1) ((horizon i+1).log2+1) (primes i).powerset (priceProbe i)).card = 0) :',
     probes+'\nprivate theorem prices_ok (i : ℕ) (flags : scanFlags i) (checked : priceScan i = true) :')
once('private theorem edges_ok (i : ℕ) (checked :\n    (upperFailures (cutoff i) ((cutoff i+1).log2+1) (primes i).powerset (edgeProbe i)).card = 0) :',
     'private theorem edges_ok (i : ℕ) (flags : scanFlags i) (checked : edgeScan i = true) :')
once('upperEntry _ _ _ (priceProbe i) checked k j U hU hk bound','subsetEntry i _ _ (priceProbe i) flags checked k j U hU hk bound')
once('upperEntry _ _ _ (edgeProbe i) checked k j U hU hk bound','subsetEntry i _ _ (edgeProbe i) flags checked k j U hU hk bound')
once('   scalar i ∧ mersenne i ∧\n   finite (primes i).powerset (special i) (dspecial i) ∧\n   (upperFailures (horizon i+1) ((horizon i+1).log2+1) (primes i).powerset (priceProbe i)).card = 0 ∧\n   (upperFailures (cutoff i) ((cutoff i+1).log2+1) (primes i).powerset (edgeProbe i)).card = 0)',
     '   scanFlags i ∧ scalar i ∧ mersenne i ∧ specialScan i=true ∧ priceScan i=true ∧ edgeScan i=true)')
once('dsimp only [ok,scalar,mersenne,finite]','dsimp only [ok,scanFlags,scalar,mersenne]')
once('obtain ⟨sc,me,sp,pr,ed⟩ := cert','obtain ⟨flags,sc,me,sp,pr,ed⟩ := cert')
once('(fromFinite _ _ (dspecial i) sp)\n        (prices_ok i pr)\n        (edges_ok i ed)','(specials_ok i flags sp)\n        (prices_ok i flags pr)\n        (edges_ok i flags ed)')
assert 'upperFailures' not in s and 'upperEntry' not in s
assert len(s.encode())<=524288
(p/'Subset61.lean').write_text(s)
(p/'subset-source.json').write_text(json.dumps({"original_git_blob":"6092b16879326a6df120e2dbe0f62380671afe56","candidate_blob":blob(s),"size":len(s.encode()),"sha256":hashlib.sha256(s.encode()).hexdigest()},indent=2)+'\n')
