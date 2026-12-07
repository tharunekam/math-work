"""Release only W868 catalogue jobs whose exact native prerequisite sources passed.

Compilation remains in the existing serialized certificate runner. This watcher
only renames the explicitly listed held request files after matching receipt
module, source digest, strict native exit and the runner's axiom audit.
"""
import hashlib
import json
from pathlib import Path
import time

WORKER = Path(__file__).resolve().parents[1]
BASE = Path((WORKER / 'ci/kernel/work-path').read_text().strip())
QUEUE = BASE / 'certificate-queue'
OUTPUTS = BASE / 'recorded-native-outputs'
LOG = BASE / 'critical-sat/nine-catalogue-release.log'
CLOSE = BASE / 'critical-sat/close-nine-catalogue-release'

JOBS = {
    '07-nine-catalogue': [],
    '07-nine-catalogue-rows': ['07-nine-catalogue'],
    '07-nine-catalogue-filter': ['07-nine-catalogue-rows'],
    '07-nine-catalogue-zcached': ['07-nine-catalogue-rows'],
    '07-nine-catalogue-zzboolean': ['07-nine-catalogue-zcached'],
    '08-nine-catalogue-data': ['07-nine-catalogue-rows'],
    '08a-nine-boolean-pilot-data': ['08-nine-catalogue-data'],
    '08b-nine-boolean-pilot': ['07-nine-catalogue-zzboolean', '08a-nine-boolean-pilot-data'],
    '07z-nine-filter-boolean': ['07-nine-catalogue-zzboolean', '07-nine-catalogue-filter'],
    '08c-nine-seven-filter': ['08-nine-catalogue-data', '07z-nine-filter-boolean'],
}


def record(message):
    line = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()) + ' ' + message
    with LOG.open('a') as handle:
        handle.write(line + '\n')
    print(line, flush=True)


def configuration(stem):
    for suffix in ('.held', '.json', '.done'):
        path = QUEUE / (stem + suffix)
        if path.exists():
            return json.loads(path.read_text())
    raise FileNotFoundError(stem)


def main():
    jobs = {name: configuration(name) for name in JOBS}
    seen = {}
    receipts = {}
    announced = set()
    record('started exact-source catalogue prerequisite release')
    while not CLOSE.exists():
        for path in OUTPUTS.glob('*.json'):
            modified = path.stat().st_mtime_ns
            if seen.get(path) == modified:
                continue
            seen[path] = modified
            try:
                value = json.loads(path.read_text())
            except (OSError, json.JSONDecodeError):
                continue
            strict = '-DwarningAsError=true' in value.get('command', [])
            native = '4.33.1' in value.get('compiler', '')
            if (value.get('passed') is True and value.get('lean_exit') == 0
                    and value.get('source_identical') is True and strict and native):
                receipts[(value.get('module'), value.get('sha256'))] = value
        passed = {}
        for name, job in jobs.items():
            digest = hashlib.sha256(Path(job['source']).read_bytes()).hexdigest()
            passed[name] = (job['module'], digest) in receipts
            if passed[name] and name not in announced:
                announced.add(name)
                record('verified ' + name + ' sha256 ' + digest)
        for name, dependencies in JOBS.items():
            held = QUEUE / (name + '.held')
            pending = QUEUE / (name + '.json')
            if held.exists() and not pending.exists() and all(passed[dep] for dep in dependencies):
                held.replace(pending)
                record('released ' + name)
        if all(passed.values()):
            record('all listed exact-source jobs passed')
            return
        time.sleep(20)
    record('stopped by explicit local sentinel')


if __name__ == '__main__':
    main()
