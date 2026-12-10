"""Run the exact checker command and record stdlib child-resource measurements."""
from pathlib import Path
import datetime
import json
import resource
import shlex
import subprocess
import sys
import time

result = Path(sys.argv[1])
command = sys.argv[2:]
assert command[:2] == ['bash', 'tools/check.sh'] and len(command) == 4
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
(result / 'checker-started-utc.txt').write_text(started + '\n')
before = resource.getrusage(resource.RUSAGE_CHILDREN)
start = time.monotonic()
process = subprocess.Popen(command)
(result / 'checker-pid.txt').write_text(str(process.pid) + '\n')
code = process.wait()
elapsed = time.monotonic() - start
after = resource.getrusage(resource.RUSAGE_CHILDREN)
finished = datetime.datetime.now(datetime.timezone.utc).isoformat()
(result / 'checker-finished-utc.txt').write_text(finished + '\n')
fields = ['ru_utime', 'ru_stime', 'ru_maxrss', 'ru_ixrss', 'ru_idrss', 'ru_isrss',
          'ru_minflt', 'ru_majflt', 'ru_nswap', 'ru_inblock', 'ru_oublock',
          'ru_msgsnd', 'ru_msgrcv', 'ru_nsignals', 'ru_nvcsw', 'ru_nivcsw']
record = {
    'method': 'Python resource.getrusage(RUSAGE_CHILDREN) around the unchanged subprocess; monotonic elapsed. GNU time is unavailable.',
    'command': command,
    'started_utc': started,
    'finished_utc': finished,
    'elapsed_seconds': elapsed,
    'subprocess_returncode': code,
    'usage_before': {field: getattr(before, field) for field in fields},
    'usage_after': {field: getattr(after, field) for field in fields},
    'usage_delta': {field: getattr(after, field) - getattr(before, field)
                    for field in fields if field != 'ru_maxrss'},
    'maximum_resident_set_kib': after.ru_maxrss,
}
(result / 'resources.json').write_text(json.dumps(record, indent=2) + '\n')
lines = [record['method'], 'Command: ' + shlex.join(command),
         'Start UTC: ' + started, 'End UTC: ' + finished,
         'Elapsed wall seconds: ' + str(elapsed),
         'User seconds: ' + str(record['usage_delta']['ru_utime']),
         'System seconds: ' + str(record['usage_delta']['ru_stime']),
         'Maximum resident set size (KiB): ' + str(after.ru_maxrss),
         'Subprocess return code: ' + str(code)]
lines += [name + ': ' + str(value) for name, value in record['usage_delta'].items()]
(result / 'resources.txt').write_text('\n'.join(lines) + '\n')
raise SystemExit(code if code >= 0 else 128 - code)
