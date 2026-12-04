"""Record compiler output and axioms for the A087597 modular identities."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

FILES = {'ModularCertificate.lean': ('cf797e84801e40159848453ac6cceec750eaef0d87b702239967a0e9bbf6e909', ["A087597.ModularCertificate.reducedBlocks_eq","A087597.ModularCertificate.index_sum_eq","A087597.ModularCertificate.divides_reducedBlocks","A087597.ModularCertificate.discriminant_from_blocks","A087597.ModularCertificate.counts_cancel"])}


def main():
    formal, results = map(Path, sys.argv[1:])
    rows = []
    for name, (expected, thms) in FILES.items():
        source = Path(__file__).resolve().with_name(name)
        assert hashlib.sha256(source.read_bytes()).hexdigest() == expected
        cmd = ['lake', 'env', 'lean', str(source)]
        p = subprocess.run(cmd, cwd=formal, capture_output=True, timeout=480)
        log = p.stdout+p.stderr
        (results/(name+'.log')).write_bytes(log)
        print(log.decode('utf8'), flush=True)
        axes = {}
        for t in thms:
            found = list(re.finditer(r"^'"+re.escape(t)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$", log.decode('utf8'), re.M))
            if len(found) != 1:
                axes[t] = None
            else:
                axes[t] = [z.strip() for z in (found[0].group(1) or '').split(',') if z.strip()]
        good = p.returncode == 0 and all(a is not None and set(a) <= {'propext','Classical.choice','Quot.sound'} for a in axes.values())
        rows.append(dict(source=name, sha256=expected, command=cmd, returncode=p.returncode, dependencies=axes,
                         log_sha256=hashlib.sha256(log).hexdigest(), passed=good))
    receipt = dict(scope='stationary block-count and discriminant identities for the A087597 construction',
                   research_commit=os.environ['GITHUB_SHA'], actions_run=os.environ['GITHUB_RUN_ID'],
                   compiler=(results/'lean-version.txt').read_text().strip(), files=rows,
                   passed=all(r['passed'] for r in rows))
    (results/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('W53_MODULAR_RECEIPT '+json.dumps(receipt), flush=True)
    return 0 if receipt['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
