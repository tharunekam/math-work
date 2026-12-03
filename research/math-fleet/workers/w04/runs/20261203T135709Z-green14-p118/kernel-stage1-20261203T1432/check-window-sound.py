#!/usr/bin/env python3
"""Check generic packed-window lemmas; no complete Green14 claim."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

root = Path(__file__).resolve().parent
runtime = root.parent / 'lean-runtime'
source = root / os.environ.get('W04_HELPER_SOURCE', 'BitWindowSound.lean')
tag = os.environ.get('W04_WINDOW_CHECK_TAG', 'window-sound-v1')
dest = root / tag
dest.mkdir(exist_ok=False)
raw = source.read_bytes()
sha = lambda b: hashlib.sha256(b).hexdigest()
utc = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
guard = b'''\n#check (Green14Packed.window15_correct : forall bits cover step : Nat,
  Green14Packed.WindowCorrect bits step 15 (Green14Packed.window15 bits cover step))
#check (Green14Packed.expand15_correct : forall anchors step : Nat,
  Green14Packed.SpreadCorrect anchors step 14 (Green14Packed.expand15 anchors step))
#print axioms Green14Packed.window15_correct
#print axioms Green14Packed.expand15_correct
#print axioms Green14Packed.almost_forces
'''
if os.environ.get('W04_HELPER_KIND') == 'geometry':
    guard = b'\n#check Green14Packed.lowMask_lane\n#check Green14Packed.shiftLeft_lane\n#check Green14Packed.shiftRight_lane\n#print axioms Green14Packed.lowMask_lane\n#print axioms Green14Packed.shiftLeft_lane\n#print axioms Green14Packed.shiftRight_lane\n'
staged = dest / 'WindowAudit.lean'
staged.write_bytes(raw + guard)
cmd = ['timeout', '180', 'lake', 'env', 'lean', '--json', str(staged)]
record = {'scope': 'generic packed-window helpers only; no board closure',
          'started_at': utc(), 'source_sha256': sha(raw), 'source_bytes': len(raw),
          'guarded_source_sha256': sha(staged.read_bytes()), 'command': cmd,
          'cwd': str(runtime / 'formal-conjectures'), 'status': 'running',
          'official_checker_run': False, 'full_H2_checked': False,
          'script_sha256': sha(Path(__file__).read_bytes()), 'helper_file': source.name}
(dest / 'run.json').write_text(json.dumps(record, indent=2) + '\n')
start = time.monotonic()
with (dest / 'stdout.jsonl').open('wb') as out, (dest / 'stderr.log').open('wb') as err:
    proc = subprocess.run(cmd, cwd=runtime / 'formal-conjectures', stdout=out, stderr=err)
record.update(status='finished', finished_at=utc(), exit_code=proc.returncode,
              seconds=round(time.monotonic() - start, 3),
              max_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
              source_unchanged=source.read_bytes() == raw,
              guarded_source_unchanged=staged.read_bytes() == raw + guard)
record['outputs'] = {p.name: {'bytes': p.stat().st_size, 'sha256': sha(p.read_bytes())}
                     for p in [dest / 'stdout.jsonl', dest / 'stderr.log']}
(dest / 'run.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record), flush=True)
raise SystemExit(proc.returncode)
