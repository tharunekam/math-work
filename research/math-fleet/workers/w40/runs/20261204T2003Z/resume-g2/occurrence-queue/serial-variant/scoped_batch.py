"""Drive upstream batch_check.sh commit with an authenticated source and observe its cgroup from outside."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import lzma
import os
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent.parent
STAGED = BASE / 'occurrence-official-stage'
WS = Path('canonical').resolve()
FC = Path('formal').resolve()
RESULTS = Path('results').resolve()
BC = Path('scoped-batch').resolve()
CG = Path('/sys/fs/cgroup')
REQ = json.loads((HERE / 'official-request.json').read_bytes())


def save(name, obj):
    dest = RESULTS / name
    tmp = dest.with_suffix(dest.suffix + '.tmp')
    tmp.write_text(json.dumps(obj, indent=2) + '\n')
    tmp.replace(dest)


def git(*args, env=None, stdin=None):
    return subprocess.check_output(['git', '-C', WS, *args], env=env, text=True, input=stdin).strip()


def materialize():
    source = (HERE / REQ['submission_xz']).read_bytes()
    if len(source) != REQ['submission_xz_bytes'] or sha256(source).hexdigest() != REQ['submission_xz_sha256']:
        raise ValueError('Compressed candidate mismatch')
    plain = lzma.decompress(source, format=lzma.FORMAT_XZ)
    if len(plain) != REQ['submission_bytes'] or sha256(plain).hexdigest() != REQ['submission_sha256']:
        raise ValueError('Expanded candidate mismatch')
    STAGED.mkdir(exist_ok=True)
    (STAGED / Path(REQ['submission']).name).write_bytes(plain)
    shutil.copyfile(HERE / 'official-request.json', STAGED / 'official-request.json')
    shared = BASE / 'reflection-candidate/warm_check.py'
    shutil.copyfile(shared, STAGED / 'warm_check.py')
    save('expanded-source.json', dict(source=REQ['submission'], xz_sha256=sha256(source).hexdigest(),
        sha256=sha256(plain).hexdigest(), bytes=len(plain), warm_driver_sha256=sha256(shared.read_bytes()).hexdigest()))


def scope_path(pid):
    for row in Path('/proc', str(pid), 'cgroup').read_text().splitlines():
        if row.startswith('0::'):
            return CG / row[3:].lstrip('/')
    raise ValueError('A unified cgroup v2 mount is required')


def counters(group):
    data = {}
    for name in ('memory.current', 'memory.peak', 'memory.max', 'memory.swap.current', 'memory.swap.max'):
        data[name] = (group / name).read_text().strip()
    for name in ('memory.events', 'memory.events.local', 'memory.stat'):
        path = group / name
        if path.exists():
            pairs = [s.split() for s in path.read_text().splitlines()]
            data[name] = {k:int(v) for k,v in pairs if name != 'memory.stat' or k in ('anon','file','kernel','shmem','active_file','inactive_file')}
    return data


def assert_cap(stats):
    if (stats['memory.max'], stats['memory.swap.max']) != (str(REQ['max_scope_bytes']), str(REQ['max_scope_swap_bytes'])):
        raise RuntimeError('The effective scope limits differ from the request')


def preflight():
    if git('rev-parse','HEAD') != REQ['upstream_base']:
        raise ValueError('Wrong upstream base')
    if git('rev-parse','HEAD:tools/batch_check.sh') != REQ['batch_checker_git_blob'] or git('rev-parse','HEAD:.github/workflows/batch-check.yml') != REQ['batch_workflow_git_blob']:
        raise ValueError('Wrong upstream batch policy')
    if os.environ.get('ImageOS') != 'ubuntu26' and 'VERSION_ID="26.04"' not in Path('/etc/os-release').read_text():
        raise RuntimeError('This run requires Ubuntu 26.04')
    BC.mkdir(exist_ok=True)
    sub = ['sudo','-n','systemd-run','--quiet','--scope','--unit=w40-occurrence-preflight',
           '-p','MemoryMax=6G','-p','MemorySwapMax=0','--uid='+str(os.getuid()),'--gid='+str(os.getgid()),'--',
           sys.executable, str(HERE / 'scoped_batch.py'), 'probe-inside']
    subprocess.run(sub,check=True)
    probe = json.loads((RESULTS / 'scope-preflight.json').read_bytes())
    assert_cap(probe['cgroup'])
    # The actual batch harness reads this per-job flag after the same systemd/bubblewrap capability probe.
    # Creating it only on a successful probe ensures a subsequent scope-launch failure cannot select the uncapped fallback.
    (BC / 'cap.ok').touch()
    (WS / 'statements').mkdir(exist_ok=True)
    env = dict(os.environ, GIT_INDEX_FILE=str(BC / 'one-file.index'))
    git('read-tree','HEAD',env=env)
    blob = git('hash-object','-w',REQ['submission'])
    git('update-index','--add','--cacheinfo','100644,' + blob + ',' + REQ['submission'],env=env)
    tree = git('write-tree',env=env)
    commit = git('-c','user.name=W40 checker','-c','user.email=w40@users.noreply.github.com','commit-tree',tree,'-p',REQ['upstream_base'],stdin='Check one occurrence-queue submission\n')
    diff = git('diff-tree','--no-commit-id','--name-status','-r',REQ['upstream_base'],commit)
    if diff != 'A\t' + REQ['submission']:
        raise ValueError('Expected exactly one added Lean proof: ' + diff)
    save('batch-input.json', dict(request=REQ, input_commit=commit, input_blob=blob, diff=diff,
         main_at=git('rev-parse','HEAD'), checker_git_blob=git('rev-parse','HEAD:tools/check.sh'),
         actual_os_release=Path('/etc/os-release').read_text(), runner_image=os.environ.get('ImageOS'),
         runner_image_version=os.environ.get('ImageVersion'), observer_cgroup=str(scope_path(os.getpid())),
         scope_probe_command=sub))


def probe_inside():
    group = scope_path(os.getpid())
    counts = counters(group)
    assert_cap(counts)
    probe = ['bwrap','--unshare-all','--die-with-parent','--ro-bind','/usr','/usr','--symlink','usr/bin','/bin',
             '--symlink','usr/lib','/lib','--symlink','usr/lib64','/lib64','--proc','/proc','--dev','/dev','--tmpfs','/tmp','/usr/bin/true']
    subprocess.run(probe,check=True)
    save('scope-preflight.json',dict(path=str(group), cgroup=counts, bwrap_command=probe, bwrap_exit=0))


def locate_checker():
    for comm in Path('/proc').glob('[0-9]*/comm'):
        try:
            if comm.read_text().strip() not in ('bwrap','bash','timeout'):
                continue
            args = (comm.parent / 'cmdline').read_bytes().split(b'\0')
            if b'/work/out/verdict.json' in args and REQ['submission'].encode() in args:
                group = scope_path(comm.parent.name)
                if group.name.endswith('.scope') and group != scope_path(os.getpid()):
                    return group
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return None


def lean_processes(group):
    seen = []
    for pid in (group / 'cgroup.procs').read_text().split():
        try:
            root = Path('/proc',pid)
            if (root / 'comm').read_text().strip() not in ('lean','lake'):
                continue
            argv = (root / 'cmdline').read_bytes().decode(errors='replace').split('\0')
            args = [Path(a).name for a in argv if a.endswith(('.lean','.olean','.setup.json')) or a in ('--json','build')]
            status = dict(line.split(':',1) for line in (root / 'status').read_text().splitlines() if ':' in line)
            seen.append(dict(pid=int(pid), arguments=args, rss=status.get('VmRSS','').strip(),threads=status['Threads'].strip()))
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            pass
    return seen


def check():
    inp = json.loads((RESULTS / 'batch-input.json').read_bytes())
    work = BC / 'input'
    cmd = ['bash','tools/batch_check.sh','commit',str(work),'0',inp['input_commit']]
    env = dict(os.environ, BC=str(BC),WS=str(WS),OMA_FC=str(FC),ELAN_HOME=str(Path.home()/'.elan'),CHECK_MEM='6G')
    group = None
    peak = 0
    last_events = None
    events = None
    last_sample = 0
    start = time.monotonic()
    with (RESULTS/'batch.log').open('w') as log, (RESULTS/'scope-samples.jsonl').open('w') as stream:
        proc = subprocess.Popen(cmd, cwd=WS,env=env,stdout=log,stderr=subprocess.STDOUT)
        while proc.poll() is None:
            if group is None:
                group = locate_checker()
            if group:
                try:
                    data = counters(group)
                    assert_cap(data)
                    events = data['memory.events']
                    peak = max(peak,int(data['memory.peak']))
                    if time.monotonic() - last_sample >= 2 or events != last_events:
                        selected = dict(utc=datetime.now(timezone.utc).isoformat(),scope=str(group),counters=data,lean=lean_processes(group))
                        print(json.dumps(selected),file=stream,flush=True)
                        if not (RESULTS/'scope-first.json').exists():
                            save('scope-first.json',selected)
                        if selected['lean'] and not (RESULTS/'submission-first.json').exists() and any(
                                a.startswith('OMASubmission_') for p in selected['lean'] for a in p['arguments']):
                            save('submission-first.json',selected)
                        last_sample = time.monotonic()
                        last_events = events
                except (FileNotFoundError, ProcessLookupError):
                    pass
            time.sleep(0.15)
    for name in ('verdict.json','sandbox.log','lint.json','lint.log'):
        if (work/name).is_file():
            shutil.copyfile(work/name,RESULTS/name)
    verdict = json.loads((work/'verdict.json').read_bytes()) if (work/'verdict.json').is_file() else None
    if group:
        state = subprocess.run(['systemctl','show',group.name,'-p','Result','-p','MemoryPeak','-p','MemoryCurrent','-p','MemorySwapPeak'],capture_output=True,text=True)
        save('systemd-final.json',dict(exit=state.returncode,stdout=state.stdout,stderr=state.stderr))
        journal = subprocess.run(['sudo','-n','journalctl','-k','-b','--no-pager','-o','short-iso'],text=True,capture_output=True)
        save('kernel-oom-events.json',dict(journal_exit=journal.returncode,scope=group.name,
              matching_lines=[line for line in journal.stdout.splitlines() if group.name in line and ('oom' in line.lower() or 'killed' in line.lower())]))
    report = dict(command=cmd, process_exit=proc.returncode, elapsed_seconds=round(time.monotonic()-start,3),
        scope=str(group) if group else None, max_observed_memory_peak_bytes=peak, last_observed_memory_events=events,
        verdict=verdict, cap_marker=(BC/'cap.ok').exists(), uncapped_marker=(BC/'cap.no').exists())
    save('batch-result.json',report)
    print(json.dumps(report),flush=True)
    if not group or report['uncapped_marker'] or proc.returncode or not verdict:
        raise SystemExit(2)
    raise SystemExit({'accepted':0,'rejected':1,'fault':2}.get(verdict['verdict'],2))


if __name__ == '__main__':
    RESULTS.mkdir(exist_ok=True)
    {'materialize':materialize,'preflight':preflight,'probe-inside':probe_inside,'check':check}[sys.argv[1]]()
