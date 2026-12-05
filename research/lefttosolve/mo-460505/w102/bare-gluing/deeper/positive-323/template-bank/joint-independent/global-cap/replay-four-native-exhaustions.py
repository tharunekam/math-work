"""Replay four native-host exhaustion proofs against independently enumerated signed tables.

Usage: python3 replay-native-exhaustions.py RECEIPT_DIRECTORY BINARY_INPUT_DIRECTORY
The first directory is the W102 template-bank/joint-independent/global-cap directory.
The four little-endian binary inputs are verified against their published SHA-256 values.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

FILE_HASHES = {
    'geometry.bin': '2f5722dcfb1c631ee53742ddaefdfe3353d1049ab3eefd1c89738e4a3921600a',
    'labels.bin': '00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981',
    'flags.bin': '02a140bb3bed664947680fb5cdf201cfe847406cb47db7574140de55e5dbeede',
    'absolute624311.bin': 'bbb0193000eda6cf4d33b881273f1f58c39fc275fe4650558ba91f13055f91bf',
}

def digest(path):
    with open(path, 'rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def run(files, matrices, temp):
    for name, expected in FILE_HASHES.items():
        if digest(matrices/name) != expected:
            raise ValueError(f'Input digest mismatch for {name}')
    exe = temp/'replay-native-stage'
    build = ['g++','-std=c++20','-O1','-g0',str(files/'native-pencil-stage-replay.cpp'),'-o',str(exe)]
    subprocess.run(build,check=True)
    receipts = {}
    checks = []
    geometry_module = files/'verify-native-equivalences.py'
    base = files/'native-short-equivalences-and-1996.json'
    run_checker = files/'check-exhaustive-native-host-prefix.py'
    old29 = files/'native-support29-pencil-complete.json'
    old24 = temp/'initial-support24.json'
    old24.write_text(json.dumps({'remaining_on_support':1057,'excluded_signed_row_ids':[]}))
    records = {i: files/f'native-27-10-19-{i}-complete-obstruction.json' for i in (147,148,676)}
    records[534] = files/'native-27-10-19-417-29-534-obstruction.json'
    for n,path in records.items():
        receipts[n] = json.loads(path.read_text())

    def stage(state, models, label, target):
        lines = [' '.join(map(str,[m['support'],m['id'],*(n for x in m['cells'] for n in x)])) for m in models]
        inputs = temp/f'{label}-model.txt'
        inputs.write_text('\n'.join(lines)+'\n')
        for step in range(1,5):
            prefix=temp/f'{label}-{step}'
            result=subprocess.run([str(exe),str(matrices/'geometry.bin'),str(state[0]),str(state[1]),str(inputs),str(prefix)],check=True,capture_output=True,text=True)
            physical=Path(str(prefix)+'-physical.bin')
            state=(Path(str(prefix)+'-keys.bin'),Path(str(prefix)+'-flags.bin'))
            found=digest(physical)
            checks.append({'prefix':label,'step':step,'stage':json.loads(result.stdout),'physical_sha256':found})
            if found==target:
                return state,physical
        raise ValueError(f'Stage {label} did not reproduce its physical membership ledger')

    bare=(matrices/'labels.bin',matrices/'flags.bin')
    root,_=stage(bare,receipts[147]['prefix_signed_tables'][:1],'27-10','69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e')
    verdicts={}
    for n in (147,148,676,534):
        receipt=receipts[n]
        models=receipt['prefix_signed_tables']
        parent=n if n!=534 else 417
        goal=receipt['pair_ledger_sha256'] if n!=534 else '44cfa3c0185ac5db8a64dfb657894e24536cd0d3a47b8aa9b0af9a9c8c9e4a50'
        state,physical=stage(root,models[:2],f'27-10-19-{parent}',goal)
        child='none'
        if n==147:
            third=receipt['third_remaining_incidence_ledger']
            _,child=stage(state,[*models,third['model']],'147-4041',third['physical_sha256'])
        if n==534:
            _,physical=stage(state,models,'417-534',receipt['pair_ledger_sha256'])
        args=[str(x) for x in [sys.executable,run_checker,records[n],base,old24 if n==534 else old29,geometry_module,physical,child,matrices/'absolute624311.bin']]
        result=subprocess.run(args,check=True,capture_output=True,text=True)
        verdicts[str(n)]=json.loads(result.stdout)
    return {'short_cap_specimen':323,'verified_inputs':FILE_HASHES,'compiler':subprocess.check_output(['g++','-dumpfullversion'],text=True).strip(),'python':sys.version.split()[0],'stages':checks,'canonical_exhaustions':verdicts}

if __name__=='__main__':
    if len(sys.argv)!=3:
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory(prefix='w102-verify-native-') as tmp:
        print(json.dumps(run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(tmp)),separators=(',',':')))
