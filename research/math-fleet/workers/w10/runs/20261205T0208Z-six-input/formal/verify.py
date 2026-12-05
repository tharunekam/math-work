"""Compile each source at the pinned catalogue toolchain and audit its printed axioms."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
DECLS = {'Period.lean': 'MO511399.Period.period', 'Three.lean': 'MO511399.Three.positive_example', 'Witness.lean': 'MO511399.Witness.six', 'Shape.lean': 'MO511399.Shape.noThreeSquares', 'Infinite.lean': 'MO511399.Three.unbounded', 'Five.lean': 'MO511399.Sadowski.registered_lower_bound', 'Contact.lean': 'MO511399.Contact.no_triple_contact', 'Orbit.lean': 'MO511399.Orbit.no_three_marks', 'EightPair.lean': 'MO511399.EightPair.no_matched_ratio_eight'}

def main():
    project, out = map(Path, sys.argv[1:])
    results = []
    for filename, decl in DECLS.items():
        src = Path(__file__).with_name(filename).read_bytes()
        dest = project / filename
        dest.write_bytes(src)
        cmd = ['lake', 'env', 'lean']
        if filename in {'Period.lean', 'Three.lean', 'Contact.lean'}:
            cmd += ['-o', str(project/'.lake/build/lib/lean'/dest.with_suffix('.olean').name)]
        cmd.append(str(dest))
        ran = subprocess.run(cmd, cwd=project, capture_output=True, timeout=900)
        log = ran.stdout + ran.stderr
        (out / (filename + '.log')).write_bytes(log)
        print(log.decode(), flush=True)
        pat = r"^'" + re.escape(decl) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$"
        matches = re.findall(pat, log.decode(), re.M)
        axes = [a.strip() for a in matches[0].split(',') if a.strip()] if len(matches) == 1 else None
        passed = ran.returncode == 0 and axes is not None and set(axes) <= ALLOWED
        results.append({'source': filename, 'source_sha256': hashlib.sha256(src).hexdigest(),
                        'command': cmd, 'exit_code': ran.returncode, 'axioms': axes,
                        'stdout_stderr_sha256': hashlib.sha256(log).hexdigest(), 'passed': passed})
    receipt = dict(research_commit=os.environ['GITHUB_SHA'], run=os.environ['GITHUB_RUN_ID'],
                   lean=(out/'lean-version.txt').read_text().strip(),
                   scope='MO511399 unbounded five-input family and five-input lower bound, unbounded three-input family, all-height shape exclusion and six-witness sufficiency, all-positive-slope curvature and triple-contact exclusion plus three-translate orbit and full x,8x leading-squareclass obstructions; six-input root open',
                   files=results, passed=all(r['passed'] for r in results))
    (out/'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print('MO511399_AUX_RECEIPT', json.dumps(receipt), flush=True)
    return 0 if receipt['passed'] else 1

if __name__ == '__main__':
    raise SystemExit(main())
