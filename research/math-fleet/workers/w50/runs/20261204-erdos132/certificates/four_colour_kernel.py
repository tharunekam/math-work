"""Check a shard of the exact planar-pattern obstruction identities in Lean."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

from emit_pattern_certificate import emit_compact

SOURCE = 'alonamit1729/planar-distance-sets@2291ca086a40cbe91af37edcaaa608d5d0b4cab1'
HEADER = ('import PatternSoundness\nimport Mathlib.Data.Fin.VecNotation\n'
          'import Mathlib.Tactic.NormNum\n')
PROOF = re.compile(r"^'([^']+\.impossible)' (?:depends on axioms:|does not depend on any axioms)", re.M)


def check_batch(rows, module, audit):
    declarations = set()
    chunks = [HEADER, 'set_option maxHeartbeats 2000000\n']
    for row in rows:
        text = emit_compact(row)
        if not text.startswith(HEADER):
            raise ValueError('The emitter uses a different import header')
        chunks.append(text.removeprefix(HEADER))
        name = 'Erdos132.CompactPattern.P' + '_'.join(map(str, row['pattern'])) + '.impossible'
        if name in declarations:
            raise ValueError('Duplicate certificate ' + name)
        declarations.add(name)
    src = Path(module + '.lean')
    src.write_text('\n'.join(chunks))
    command = ['lean', '-o', module + '.olean', str(src)]
    print('+', *command, 'source sha256', hashlib.sha256(src.read_bytes()).hexdigest(), flush=True)
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end='', flush=True)
    print('Lean exit', result.returncode, flush=True)
    result.check_returncode()
    log = Path(module + '.log')
    log.write_text(result.stdout)
    subprocess.run([sys.executable, audit, src, log], check=True)
    reported = PROOF.findall(result.stdout)
    if len(reported) != len(declarations) or set(reported) != declarations:
        raise ValueError('The compiled theorem names differ from the input patterns')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('digest')
    parser.add_argument('shard', type=int)
    parser.add_argument('shards', type=int)
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards:
        raise ValueError('The shard must belong to the specified partition')
    raw = args.corpus.read_bytes()
    if hashlib.sha256(raw).hexdigest() != args.digest:
        raise ValueError('Input certificate digest mismatch')
    rows = [json.loads(row) for row in raw.splitlines()]
    if len({(r['n'], tuple(r['pattern'])) for r in rows}) != len(rows):
        raise ValueError('Certificate patterns must be unique')
    selected = rows[args.shard::args.shards]
    print(SOURCE, 'aggregate input', args.digest, 'total', len(rows),
          'shard', args.shard, 'selected', len(selected), flush=True)
    audit = Path(__file__).resolve().parent.parent / 'checks' / 'audit_lean_log.py'
    for offset in range(0, len(selected), 8):
        check_batch(selected[offset:offset+8], f'FourColour{args.shard}Batch{offset//8}', audit)
    print('Verified', len(selected), 'exact obstruction theorems', flush=True)


if __name__ == '__main__':
    main()
