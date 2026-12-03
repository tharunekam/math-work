"""Passively record the official checker's own process tree and host memory.

No compiler flags, source, environment, locks, or process priorities are changed.
RSS is not exclusive memory: shared mappings can be counted in several processes.
The host OOM counter is global and cannot alone attribute a failure to this tree.
"""
from pathlib import Path
import datetime
import json
import subprocess
import time


def process_status(pid):
    try:
        fields = {}
        for line in (Path('/proc') / str(pid) / 'status').read_text().splitlines():
            key, _, value = line.partition(':')
            fields[key] = value.strip()
        return {
            'pid': int(pid), 'ppid': int(fields['PPid']),
            'name': fields['Name'], 'threads': int(fields.get('Threads', '0')),
            'rss_kib': int(fields.get('VmRSS', '0 kB').split()[0]),
            'hwm_kib': int(fields.get('VmHWM', '0 kB').split()[0]),
        }
    except (OSError, ValueError, KeyError):
        return None


def host_memory():
    result = {}
    try:
        for line in Path('/proc/meminfo').read_text().splitlines():
            key, _, value = line.partition(':')
            if key in {'MemTotal', 'MemAvailable', 'SwapFree'}:
                result[key + '_kib'] = int(value.split()[0])
        for line in Path('/proc/vmstat').read_text().splitlines():
            key, value = line.split()
            if key in {'oom_kill', 'pgmajfault'}:
                result[key] = int(value)
    except (OSError, ValueError):
        pass
    return result


def run_monitored(cmd, cwd, output_dir, attempt):
    output_dir = Path(output_dir)
    stem = output_dir / ('process-attempt-' + str(attempt))
    started = time.monotonic()
    peaks = {}
    before = host_memory()
    with stem.with_suffix('.stdout').open('wb') as stdout, \
            stem.with_suffix('.stderr').open('wb') as stderr, \
            stem.with_suffix('.jsonl').open('w') as trace:
        process = subprocess.Popen(cmd, cwd=cwd, stdout=stdout, stderr=stderr)
        while process.poll() is None:
            all_status = {}
            for entry in Path('/proc').iterdir():
                if entry.name.isdigit():
                    status = process_status(entry.name)
                    if status is not None:
                        all_status[status['pid']] = status
            descendants = {process.pid}
            while True:
                expanded = descendants | {
                    pid for pid, status in all_status.items()
                    if status['ppid'] in descendants
                }
                if expanded == descendants:
                    break
                descendants = expanded
            statuses = [all_status[pid] for pid in sorted(descendants) if pid in all_status]
            for status in statuses:
                previous = peaks.get(status['pid'])
                if previous is None or status['rss_kib'] > previous['rss_kib']:
                    peaks[status['pid']] = status
            sample = {
                'at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
                'elapsed_s': round(time.monotonic() - started, 3),
                'processes': statuses, 'host': host_memory(),
            }
            trace.write(json.dumps(sample) + '\n')
            trace.flush()
            time.sleep(1)
        code = process.wait()
    summary = {
        'command': cmd, 'cwd': str(cwd), 'exit_code': code,
        'elapsed_s': round(time.monotonic() - started, 3),
        'before': before, 'after': host_memory(),
        'peak_process_rss': sorted(peaks.values(), key=lambda x: -x['rss_kib']),
        'passive_only': True,
        'limits': 'RSS includes shared mappings; host counters are global. Sampling does not capture the exit status of grandchildren.',
    }
    stem.with_suffix('.summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return subprocess.CompletedProcess(cmd, code, stem.with_suffix('.stdout').read_bytes(),
                                      stem.with_suffix('.stderr').read_bytes())
