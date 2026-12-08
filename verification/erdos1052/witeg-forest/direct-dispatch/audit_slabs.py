"""Ask Lean for the transitive axiom set of every divisor and slab theorem."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('target')
    args = parser.parse_args()
    groups = json.loads(Path(args.target + '.json').read_text())
    declarations = []
    for name in groups[0] + groups[1]:
        source = Path(name + '.lean').read_text()
        namespace = re.search(r'^namespace (\w+)$', source, re.MULTILINE).group(1)
        declarations.extend(namespace + '.' + declaration for declaration in
                            re.findall(r'^theorem (\w+)', source, re.MULTILINE))
    audit = Path(args.target + 'Audit.lean')
    audit.write_text('import ' + args.target + '\n' +
                     ''.join('#print axioms ' + name + '\n' for name in declarations))
    command = ['lean', '-j1', '-DElab.async=false', '-DwarningAsError=true', audit.name]
    start = time.monotonic()
    result = subprocess.run(command, capture_output=True, text=True)
    elapsed = round(time.monotonic() - start, 3)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    reports = {}
    for name, axis in re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
        result.stdout,
    ):
        axioms = tuple(sorted(s.strip() for s in axis.split(',') if s.strip()))
        if set(axioms) - {'propext', 'Quot.sound', 'Classical.choice'}:
            raise ValueError((name, axioms))
        reports[name] = axioms
    if reports.keys() != set(declarations):
        raise ValueError('A declaration was left unaudited')
    counts = Counter(tuple_string for tuple_string in (', '.join(a) or 'none' for a in reports.values()))
    receipt = dict(command=command, exit_code=result.returncode, seconds=elapsed,
                   declarations=len(reports), axiom_sets=dict(sorted(counts.items())),
                   stdout_sha256=hashlib.sha256(result.stdout.encode()).hexdigest())
    Path(args.target + '-axioms.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt))


if __name__ == '__main__':
    main()
