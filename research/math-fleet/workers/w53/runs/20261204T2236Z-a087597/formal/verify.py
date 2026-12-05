"""Record compiler output and dependencies of the A087597 canonical digit-run lemmas."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

FILES = {'CanonicalDigitRun.lean': ('6de9f1f483bfa56e151ec4d28cd55f921641e787cfe6b08cd7440316abdf9724', ["A087597.DigitRun.append_digit","A087597.DigitRun.appendRun_shift","A087597.DigitRun.triangular_of_centered_square","A087597.DigitRun.infinite_of_centered_squares","A087597.DigitRun.mordell_rescale"])}
FILES["SeparatedBlocks.lean"] = ("4298316197d0279fc2c494b095d3c919b5f01a948fdc11889aa4ed8af92a4b69", [
    "A087597.SeparatedBlocks.writeSuffix_value", "A087597.SeparatedBlocks.transport",
    "A087597.SeparatedBlocks.separated"
])
FILES["LiftParity.lean"] = ("914dcedd5e08bdf0d5f3088ecfc07f6f7375293b4557aff5a730fd397487897f", [
    "A087597.LiftParity.triangular_lift", "A087597.LiftParity.remainder_parity",
    "A087597.LiftParity.opposite_parity"
])
FILES["PrefixOrbit.lean"] = ("e08f238d889d6c252fd1907ae0618b3c9cad9ad2362cce8e69b8251ac754b9b3", [
    "A087597.PrefixOrbit.prefix_span", "A087597.PrefixOrbit.no_two_in_prefix"
])
FILES["MovingCRT.lean"] = ("03c36af1c60b5bacc192bc847ff90dd22775f85ede91dbd29e1d12a10ea8cf4e", [
    "A087597.MovingCRT.mixed_shift", "A087597.MovingCRT.scaled_difference"
])


def main():
    formal, results = map(Path, sys.argv[1:])
    rows = []
    for name, (expected, thms) in FILES.items():
        source = Path(__file__).resolve().with_name(name)
        assert hashlib.sha256(source.read_bytes()).hexdigest() == expected
        project_source = formal / name
        project_source.write_bytes(source.read_bytes())
        cmd = ['lake', 'env', 'lean']
        if name == 'CanonicalDigitRun.lean':
            cmd += ['-o', str(formal / '.lake/build/lib/lean/CanonicalDigitRun.olean')]
        cmd.append(str(project_source))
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
    receipt = dict(scope='A087597 canonical digit shifts, conditional witness and Mordell algebra',
                   research_commit=os.environ['GITHUB_SHA'], actions_run=os.environ['GITHUB_RUN_ID'],
                   compiler=(results/'lean-version.txt').read_text().strip(), files=rows,
                   passed=all(r['passed'] for r in rows))
    (results/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('W53_CANONICAL_DIGIT_RECEIPT '+json.dumps(receipt), flush=True)
    return 0 if receipt['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
