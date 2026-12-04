#!/usr/bin/env python3
"""Observe an unchanged verifier subprocess without changing its result or files."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

TAIL_FILES = ('cache.stdout.log', 'cache.stderr.log', 'lint.stderr.log',
              'official-check.stdout.log', 'official-check.stderr.log')
PHASE_FILES = (
    ('result.json', 'driver_result_written'),
    ('official-check.invocation.json', 'official_check_returned'),
    ('official-check.stdout.log', 'official_check_started'),
    ('lint.invocation.json', 'lint_returned'),
    ('lint.stdout.log', 'lint_started'),
    ('compiler.json', 'compiler_identified'),
    ('cache.invocation.json', 'cache_returned'),
    ('cache.stdout.log', 'cache_started'),
    ('request.json', 'identity_preflight'),
)


def safe_tail(raw):
    """Redact URLs and credential-looking lines only in the relayed copy."""
    text = raw.decode('utf-8', errors='replace')
    text = re.sub(r'(?i)\b[A-Z][A-Z0-9+.-]*://[^\s\"\'<>]+', '[URL redacted]', text)
    text = re.sub(r'\b[\w.-]+@[\w.-]+:[^\s]+', '[SSH URL redacted]', text)
    return re.sub(r'(?im)\b(?:authorization|proxy-authorization|cookie|set-cookie|x-api-key|'
                  r'[A-Z_]*TOKEN|[A-Z_]*SECRET|password|credential)\s*[:=][^\r\n]*',
                  '[sensitive header/value redacted]', text)


def phase(results):
    for filename, name in PHASE_FILES:
        if (results / filename).exists():
            return {'inferred_phase': name, 'basis': filename}
    return {'inferred_phase': 'driver_starting', 'basis': None}


def resources(driver_pid, filesystem):
    out = {}
    try:
        mem = {line.split(':')[0]: int(line.split()[1]) * 1024
               for line in Path('/proc/meminfo').read_text().splitlines()
               if line.startswith(('MemTotal:', 'MemAvailable:', 'SwapTotal:', 'SwapFree:'))}
        out['system_memory_bytes'] = mem
        disk = os.statvfs(filesystem)
        out['filesystem_available_bytes'] = disk.f_bavail * disk.f_frsize
    except (OSError, ValueError) as error:
        out['system_resource_error'] = str(error)
    cgroup = {}
    for name in ('memory.current', 'memory.peak', 'memory.max', 'memory.events'):
        try:
            cgroup[name] = Path('/sys/fs/cgroup', name).read_text()[:512].strip()
        except OSError:
            pass
    out['cgroup_memory'] = cgroup
    processes = {}
    try:
        tick = os.sysconf('SC_CLK_TCK')
        page = os.sysconf('SC_PAGE_SIZE')
        uptime = float(Path('/proc/uptime').read_text().split()[0])
        for path in Path('/proc').iterdir():
            if not path.name.isdecimal():
                continue
            try:
                raw = (path / 'stat').read_text()
                start, end = raw.index('('), raw.rindex(')')
                fields = raw[end + 2:].split()
                pid = int(path.name)
                processes[pid] = {'pid': pid, 'ppid': int(fields[1]),
                    'name': raw[start + 1:end], 'state': fields[0],
                    'rss_bytes': int(fields[21]) * page,
                    'cpu_seconds': round((int(fields[11]) + int(fields[12])) / tick, 3),
                    'elapsed_seconds': round(uptime - int(fields[19]) / tick, 3)}
            except (OSError, ValueError, IndexError):
                pass
        family = {driver_pid}
        while True:
            expanded = family | {pid for pid, row in processes.items() if row['ppid'] in family}
            if expanded == family:
                break
            family = expanded
        rows = [processes[pid] for pid in family if pid in processes]
        out['driver_process_family_count'] = len(rows)
        out['driver_process_family_rss_sum_bytes'] = sum(row['rss_bytes'] for row in rows)
        out['processes'] = sorted(rows, key=lambda row: row['rss_bytes'], reverse=True)[:32]
    except (OSError, ValueError) as error:
        out['process_observation_error'] = str(error)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--results', type=Path, required=True)
    parser.add_argument('--observer-log', type=Path)
    parser.add_argument('--interval', type=float, default=30)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if not command:
        parser.error('provide the unchanged verifier command after --')
    if args.interval <= 0:
        parser.error('interval must be positive')
    results = args.results.resolve()
    if args.observer_log and args.observer_log.resolve().is_relative_to(results):
        parser.error('observer log must be outside the original results directory')
    log = None
    log_error = None
    if args.observer_log:
        try:
            args.observer_log.parent.mkdir(parents=True, exist_ok=True)
            log = args.observer_log.open('a', buffering=1)
        except OSError as error:
            log_error = str(error)
    started = time.monotonic()
    known = {}

    def emit(event, **fields):
        row = {'observer_event': event,
               'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
               'elapsed_seconds': round(time.monotonic() - started, 3), **fields}
        line = json.dumps(row, sort_keys=True)
        try:
            print('[verifier-observer] ' + line, flush=True)
        except OSError:
            pass
        if log:
            try:
                log.write(line + '\n')
            except OSError:
                pass

    def snapshot(pid):
        changed, tails = [], {}
        try:
            files = [p for p in results.rglob('*') if p.is_file() and not p.is_symlink()] if results.exists() else []
            for path in sorted(files):
                name = path.relative_to(results).as_posix()
                item = path.stat()
                current = (item.st_size, item.st_mtime_ns)
                if known.get(name) != current:
                    changed.append({'path': name, 'bytes': item.st_size,
                                    'event': 'created' if name not in known else 'changed'})
                    if name in TAIL_FILES and item.st_size:
                        with path.open('rb') as stream:
                            offset = max(0, item.st_size - 1200)
                            stream.seek(offset)
                            raw = stream.read(1200)
                            if offset:
                                # Do not relay a truncated credential/header or URL
                                # whose identifying prefix fell before the byte cap.
                                breaks = [at for sep in (b'\n', b'\r')
                                          if (at := raw.find(sep)) >= 0]
                                raw = raw[min(breaks) + 1:] if breaks else b''
                            tails[name] = safe_tail(raw)
                    known[name] = current
        except OSError as error:
            emit('file_observation_error', error=str(error))
        emit('snapshot', **phase(results), file_events=changed[:80],
             file_event_count=len(changed), bounded_redacted_log_tails=tails,
             resources=resources(pid, Path.cwd()))

    identity = {}
    if len(command) > 1 and Path(command[1]).is_file():
        try:
            identity = {'driver_path': command[1],
                        'driver_sha256': hashlib.sha256(Path(command[1]).read_bytes()).hexdigest()}
        except OSError as error:
            identity = {'driver_identity_observation_error': str(error)}
    emit('launch', program=Path(command[0]).name, **identity,
         observer_log_error=log_error,
         meaning='Read-only observations; unchanged child stdout/stderr are inherited and its exit status is propagated.')
    process = subprocess.Popen(command)

    def forward(signum, _frame):
        emit('received_signal', signal=signum, **phase(results))
        if process.poll() is None:
            try:
                process.send_signal(signum)
            except ProcessLookupError:
                pass

    signal.signal(signal.SIGTERM, forward)
    signal.signal(signal.SIGINT, forward)
    snapshot(process.pid)
    while True:
        try:
            code = process.wait(timeout=args.interval)
            break
        except subprocess.TimeoutExpired:
            snapshot(process.pid)
    snapshot(process.pid)
    emit('driver_exit', driver_returncode=code, **phase(results))
    if log:
        try:
            log.close()
        except OSError:
            pass
    if code < 0:
        signum = -code
        if signum not in (signal.SIGKILL, signal.SIGSTOP):
            signal.signal(signum, signal.SIG_DFL)
        os.kill(os.getpid(), signum)
    return code


if __name__ == '__main__':
    raise SystemExit(main())
