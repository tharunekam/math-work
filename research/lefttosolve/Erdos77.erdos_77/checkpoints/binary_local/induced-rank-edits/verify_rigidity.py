"""Fresh native replay of Ramsey matrix-rigidity bounds."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
AUDIT = ROOT / 'audit'
STAGE = AUDIT / 'sources'
OBJECTS = AUDIT / 'objects'
LOGS = AUDIT / 'logs'
LEAN = os.environ.get('NATIVE_LEAN', 'lean')
CORE = ["RamseyPaleyBase","RamseyPaleyIntegralMinor","RamseyPaleySchurCertificates","RamseyPaleyQuadraticCertificate","RamseyUniversalityProduct","RamseyUniversalitySparse","RamseyUniversalityBuckets","RamseyUniversalityGreedy","RamseyUniversalityInduced","RamseyUniversalityPacking","RamseyUniversalityGrowing","RamseyUniversalityRankEdits","RamseyUniversalityRankScale","RamseyPaleyTernaryCertificate"]
MATH = ["RamseyDefectTuran","RamseyPaleyMinorField","RamseyPaleySchurField","RamseyPaleyQuadraticRank","RamseyUniversalityFieldRank","RamseyUniversalityGraphRigidity","RamseyUniversalityRealRigidity","RamseyUniversalityPowerRigidity"]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(binary):
    return hashlib.sha256(binary).hexdigest()


def main():
    phase = sys.argv[1]
    if phase not in {'core', 'math'}:
        raise ValueError('Pass core or math')
    for directory in (STAGE, OBJECTS, LOGS):
        directory.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output([LEAN, '--version'], text=True).strip()
    if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise RuntimeError(version)
    env = dict(os.environ, LEAN_PATH=str(OBJECTS))
    if phase == 'math':
        libpath = subprocess.check_output(['lake', 'env', sys.executable, '-c',
            "import os;print(os.environ['LEAN_PATH'])"], cwd=ROOT/'mathlib', text=True).strip()
        env['LEAN_PATH'] += os.pathsep + libpath
    checks = []
    for name in CORE if phase == 'core' else MATH:
        source = (HERE / (name+'.lean')).read_bytes()
        target = STAGE / (name+'.lean')
        target.write_bytes(source)
        obj = OBJECTS / (name+'.olean')
        expected = re.findall(r'^#print axioms (\S+)\s*$', source.decode(), re.M)
        if not expected or len(expected) != len(set(expected)):
            raise ValueError(f'Unexpected audits for {name}')
        cmd = [LEAN, '-j1', '-DElab.async=false', '-DwarningAsError=true', '--json',
               '--root='+str(STAGE), '-o', str(obj), str(target)]
        start = time.monotonic()
        run = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = run.stdout
        (LOGS/(name+'.log')).write_bytes(log)
        audited, errors = {}, []
        for line in log.decode('utf-8', 'replace').splitlines():
            if not line.startswith('{'):
                continue
            row = json.loads(line)
            if row.get('severity') in {'error', 'warning'}:
                errors.append(row)
            info = row.get('data', '')
            hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", info)
            clean = re.fullmatch(r"'([^']+)' does not depend on any axioms", info)
            if hit:
                audited[hit[1]] = [x.strip() for x in hit[2].split(',') if x.strip()]
            if clean:
                audited[clean[1]] = []
        ok = (run.returncode == 0 and obj.exists() and obj.read_bytes()[:5] == b'olean'
              and not errors and set(audited) == set(expected)
              and all(set(ax) <= ALLOWED for ax in audited.values()))
        checks.append(dict(module=name, accepted=ok, exit=run.returncode, lean=version,
            command=cmd, seconds=round(time.monotonic()-start, 3), source_sha256=sha(source),
            stdout_sha256=sha(log), olean_sha256=sha(obj.read_bytes()) if ok else None,
            axioms=audited, diagnostics=errors))
        receipt = dict(source_commit=os.environ.get('SOURCE_SHA'), phase=phase,
            accepted=all(x['accepted'] for x in checks) and len(checks)==len(CORE if phase=='core' else MATH),
            modules=checks)
        (AUDIT/(phase+'.json')).write_text(json.dumps(receipt, indent=2)+'\n')
        print(f'{name}: exit {run.returncode}, {len(audited)} axiom audits', flush=True)
        if not ok:
            print(json.dumps(errors, ensure_ascii=True), flush=True)
    return 0 if all(item["accepted"] for item in checks) else 1


if __name__ == '__main__':
    sys.exit(main())
