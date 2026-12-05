"""Replay one immutable W51 heartbeat offline and verify Actions-log transport in Node."""

import contextlib
import datetime as dt
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys

import driver


HERE = Path(__file__).resolve().parent
PINNED = {
    'main': ('34bba808fbd0fd4567ea5ea0ce0eb52ee41f2a03', 'agent_claims.py', driver.PLANNER),
    'agent-operations': ('ec2e2f0d8d6db0b4d63d2cccae4795b2f1a227bb', 'operations.json',
                         '225373793ba373666aef2e07bf49fcd242babf6e'),
    'math-fleet-control': ('4d3fa7f9c897584c3ac9f2881cc9dbce1e34584b', 'legacy.json',
                           'c73664034838adc27d12bda4d49b11e1665014e3'),
}


class PinnedReader:
    def __init__(self, path):
        self.path = path

    def head(self, ref):
        return PINNED[ref][0]

    def file(self, path, oid):
        ref = {'tools/agent_claims.py': 'main', driver.OPERATIONS[1]: driver.OPERATIONS[0],
               driver.LEGACY[1]: driver.LEGACY[0]}[path]
        head, name, blob = PINNED[ref]
        raw = (self.path / name).read_bytes()
        assert oid == head and driver.git_blob(raw) == blob
        return raw


def main():
    reader = PinnedReader(Path(sys.argv[1]))
    now = dt.datetime.fromisoformat('2026-12-05T02:15:13Z')
    request = {'op': 'heartbeat', 'run_id': 'w51-rule30-20261205t0202z', 'generation': 3}
    receipt, proposal = driver.evaluate(reader, request, now)
    assert receipt['decision'] == 'proposal_only' and proposal['status'] == 'heartbeat'
    data = driver.proposal_bytes(proposal)
    digest = hashlib.sha256(data).hexdigest()
    lines = io.StringIO()
    with contextlib.redirect_stdout(lines):
        driver.log_proposal(data, digest)
    # GitHub prepends a timestamp to each line of a job log.
    framed = '\n'.join('2026-12-05T02:15:13Z ' + line for line in lines.getvalue().splitlines())
    node = """
const fs = require('fs');
const decode = require(process.argv[1]).decodeW51SuccessorLog;
const input = fs.readFileSync(0, 'utf8');
const verified = decode(input);
const lines = input.split('\\n');
const damaged = [lines.slice(0, -1), [...lines.slice(0, 2), ...lines.slice(1)],
                 [lines[0], lines[2], lines[1], ...lines.slice(3)],
                 [lines[0], lines[1].replace(/(CHUNK 1 )./, '$1!'), ...lines.slice(2)]];
for (const test of damaged) {
  let rejected = false;
  try { decode(test.join('\\n')); } catch { rejected = true; }
  if (!rejected) throw Error('damaged frame accepted');
}
process.stdout.write(verified.raw);
"""
    checked = subprocess.run(['node', '-e', node, str(HERE / 'decode-log.js')], input=framed.encode(),
                             capture_output=True, check=True, timeout=15)
    assert checked.stdout == data
    print(json.dumps({'mode': 'offline immutable snapshot replay', 'applied': False,
                      'checks': ['original heartbeat result', 'full registry digest',
                                 'connector log decoding', 'four damaged frames rejected'],
                      'source_heads': {k: v[0] for k, v in PINNED.items()},
                      'proposal_bytes': len(data), 'chunks': len(framed.splitlines()) - 2,
                      'proposal_sha256': digest, 'receipt': receipt}, indent=2))


if __name__ == '__main__':
    main()
