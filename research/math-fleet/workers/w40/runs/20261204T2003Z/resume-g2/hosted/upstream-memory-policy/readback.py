"""Read the exact upstream batch resource policy, host counters, and recorded W40 process samples."""
from pathlib import Path
from datetime import datetime, timezone
from hashlib import sha1, sha256
import argparse
import json
import os
import subprocess

HERE = Path(__file__).resolve().parent
BASES = ['e23bd139646f68ca7cca4ce53c0f60baffa3a18d', 'f906ee15392691c7d70e3b0eb724f46498fad997',
         'a84982c3daab1d48ffd04d9831fe138021feb098']
FILES = {
    '.github/workflows/batch-check.yml': ('9ae6ae58df1a3c515e8bad7f61873032d4437408', [57,58,68,69,70]),
    'tools/batch_check.sh': ('e85399f5ac134e0734ada759c5737f37d59776b7', [169,170,174,175,177,180,182,191,193,194,195,989,991,992]),
    'tools/check.sh': ('86418813a1ec40ac6f59c89920c7201c5788af1a', [113,201,232]),
}


def read_sources(upstream, head):
    inputs = {}
    for path, (expected, numbers) in FILES.items():
        if head:
            raw = subprocess.check_output(['git', '-C', upstream, 'show', head + ':' + path])
        else:
            raw = (upstream / path).read_bytes()
        blob = sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
        if expected != blob:
            raise ValueError('Unexpected upstream Git blob of ' + path + ': ' + blob)
        lines = raw.decode().splitlines()
        inputs[path] = {'git_blob': blob, 'sha256': sha256(raw).hexdigest(),
                        'lines': {str(n): lines[n - 1] for n in numbers}}
    return inputs


def read_host():
    mounts = Path('/proc/self/mountinfo').read_text().splitlines()
    cgroups = Path('/proc/self/cgroup').read_text().splitlines()
    local = {'cgroup_membership': cgroups, 'cgroup_mounts': [s for s in mounts if ' - cgroup' in s],
             'available_cpus': len(os.sched_getaffinity(0)), 'systemd_system_directory': Path('/run/systemd/system').is_dir()}
    for f in ('memory.current', 'memory.peak', 'memory.max', 'memory.swap.max', 'cpu.max', 'memory.events', 'memory.stat'):
        path = Path('/sys/fs/cgroup') / f
        local[f] = path.read_text().strip() if path.is_file() else None
    return local


def read_samples():
    root = HERE.parents[1] / 'reflection-candidate/direct-variant/hosted-47456323094'
    samples = []
    for stage, name in [('first','submission-0s.json'), ('second','submission-30s.json')]:
        auth = json.loads((root / stage / 'github-artifact.json').read_bytes())
        raw = (root / stage / name).read_bytes()
        if sha256(raw).hexdigest() != auth['member_sha256'][name]:
            raise ValueError('Changed proof-process measurement')
        item = json.loads(raw)['official_submission_sample']
        proc = next(p for p in item['processes'] if p['exe'] == 'lean' and any(a.startswith('OMASubmission_') for a in p['arguments']))
        samples.append({'artifact': auth['artifact_id'], 'run': auth['run_id'], 'job': auth['job_id'],
                        'utc': item['utc'], 'process': proc, 'runner_memory': item['memory']})
    return samples


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upstream', type=Path)
    parser.add_argument('--ref', choices=BASES, help='Read the specified commit in a Git clone; otherwise authenticate the source tree.')
    args = parser.parse_args()
    print(json.dumps({'observed_utc': datetime.now(timezone.utc).isoformat(), 'matching_api_checked_commits': BASES,
        'standard_lane_scope_max_bytes': 6 * 2**30, 'standard_lane_swap_max_bytes': 0,
        'optional_extra_lane_scope_max_bytes': 2 * 2**30,
        'upstream_sources': read_sources(args.upstream, args.ref),
        'sampled_upstream_job': json.loads((HERE / 'upstream-example.json').read_bytes()), 'local_host': read_host(),
        'uncapped_w40_workflow': '.github/workflows/w40-direct-chain-official.yml',
        'uncapped_w40_runner': 'ubuntu-24.04', 'uncapped_w40_process_samples': read_samples(),
        'interpretation': 'The sampler reads per-process RSS. The upstream limit is charged memory for the full scope. No W40 scope charge was measured.',
        'memory_controller_documentation': 'https://docs.kernel.org/admin-guide/cgroup-v2.html#memory'}, indent=2))
