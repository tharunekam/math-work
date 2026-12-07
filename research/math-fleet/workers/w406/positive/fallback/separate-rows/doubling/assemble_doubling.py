"""Replace the full finite candidate grid with the sound bound on repeated doubling."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
parser = argparse.ArgumentParser(__doc__)
parser.add_argument('folder', type=Path)
parser.add_argument('--source', type=Path)
parser.add_argument('--output', type=Path)
args = parser.parse_args()
folder = args.folder
source = (args.source or folder / 'Direct61.lean').read_text()
def blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
assert blob(source.encode()) == 'c7ce4d029212f9cd7061ee53ef821992dcff780f'
def replace(old,new):
    global source
    assert source.count(old) == 1, old
    source=source.replace(old,new)
core=(folder/'DoublingCore.lean').read_text().split('namespace MathFleet.W406.Doubling\n')[1].split('end MathFleet.W406.Doubling')[0]
bridge=(folder/'upper_bridge.lean.inc').read_text()
replace('private def dprice := fun i k j U => (inferInstance : Decidable (price i k j U))\nprivate def dedge := fun i k j U => (inferInstance : Decidable (edge i k j U))\n','namespace Doubling\n'+core+'end Doubling\n\n'+bridge+'\n')
replace('finite (primes i).powerset (price i) (dprice i)','(upperFailures (horizon i+1) ((horizon i+1).log2+1) (primes i).powerset (priceProbe i)).card = 0')
replace('finite (primes i).powerset (edge i) (dedge i)','(upperFailures (cutoff i) ((cutoff i+1).log2+1) (primes i).powerset (edgeProbe i)).card = 0')
replace('(fromFinite _ _ (dprice i) pr)','(prices_ok i pr)')
replace('(fromFinite _ _ (dedge i) ed)','(edges_ok i ed)')
decoder=(folder/'structural_decode.lean.inc').read_text()+'\n'
source=source[:source.index('private def readNat')]+decoder+source[source.index('private def atoms'):]
replace('letI : Decidable','let : Decidable')
replace('private def dspecial','private abbrev dspecial')
replace('private def dOk','private abbrev dOk')
payload=source.encode()
assert len(payload) <= 524288
(args.output or folder/'Fast61.lean').write_bytes(payload)
print(json.dumps({'bytes':len(payload),'git_blob':blob(payload),'sha256':hashlib.sha256(payload).hexdigest()},indent=2))
