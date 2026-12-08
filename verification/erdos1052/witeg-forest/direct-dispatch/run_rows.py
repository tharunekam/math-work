"""Generate, kernel-check, and archive persistent direct-dispatch row certificates."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import time

from seed_rows import restore

HERE = Path(__file__).resolve().parent
FOREST = HERE.parent
REFERENCE = FOREST.parent/'witeg-six-holes/replay.json'
ARCHIVE = FOREST/'dispatch/dispatch-source.tar.gz'
VERSION = 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
REFERENCE_HASH = '00320688e86106c9bf246c087ca6a625a72f3d36c7fd45788f55ef4eca33f58e'
ARCHIVE_HASH = '9ef47ec2520ad3285b2681c317d120d96f5a1f7baa50aa062536e54f027be9e1'
CHECKER = ['lean', '-j1', '-s', '65536', '-DElab.async=false', '-DwarningAsError=true']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save_json(path, value):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    os.replace(tmp, path)


def reference_rows():
    if sha(REFERENCE) != REFERENCE_HASH:
        raise ValueError('Unexpected source for the 922-row reference')
    rows = json.loads(REFERENCE.read_text())['rows']
    assert len(rows) == len({r['w'] for r in rows}) == 922
    assert sorted(rows, key=lambda r:r['w']) == rows
    return rows


def choose(rows, start, count, bases):
    if bases:
        targets = list(map(int, bases.split(',')))
        if len(targets) != len(set(targets)) or start or count:
            raise ValueError('Use distinct explicit bases or an index window')
        selected = [r for r in rows if r['w'] in set(targets)]
        if len(selected) != len(targets):
            raise ValueError('A requested base is outside the 922 registered rows')
        return selected
    if not 0 <= start < len(rows) or count < 0 or start+count>len(rows):
        raise ValueError('The requested index window is outside the catalog')
    return rows[start:start+count] if count else rows[start:]


def split_shards(rows, n):
    if not 1 <= n <= min(128, len(rows)):
        raise ValueError('Shard count must lie between 1 and the smaller of 128 and row count')
    # Place the heaviest rows first to balance worker time.
    shards = [[] for _ in range(n)]
    loads = [0]*n
    for row in sorted(rows, key=lambda r:(-r['visited'], r['w'])):
        i = min(range(n), key=lambda j:(loads[j], j))
        loads[i] += row['visited']
        shards[i].append(row)
    return [sorted(group, key=lambda r:r['w']) for group in shards]


def checked(command, work, env, log):
    before = time.monotonic()
    result = subprocess.run(command, cwd=work, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    line = dict(command=[str(c) for c in command], exit_code=result.returncode,
                seconds=round(time.monotonic()-before, 3), stdout=result.stdout)
    with log.open('a') as file:
        file.write(json.dumps(line)+'\n')
    if result.returncode:
        raise RuntimeError(f'{command[-1]} exited {result.returncode}\n{result.stdout[-2500:]}')
    return result.stdout


def get_inputs():
    if sha(ARCHIVE) != ARCHIVE_HASH:
        raise ValueError('Unexpected canonical dispatcher source archive')
    names = ['FastOnly.lean', 'FastEquiv.lean']
    sources = {name:(FOREST/'fast'/name).read_bytes() for name in names}
    with tarfile.open(ARCHIVE) as tar:
        manifest = json.load(tar.extractfile('manifest.json'))
        for entry in manifest['modules']:
            name = entry['module']+'.lean'
            data = tar.extractfile(name).read()
            if hashlib.sha256(data).hexdigest() != entry['sha256']:
                raise ValueError('Invalid module in source archive: ' + name)
            sources[name] = data
    generated = sorted(HERE.glob('*.lean'))
    sources.update({path.name:path.read_bytes() for path in generated})
    hashes = {path.name:sha(path) for path in sorted(HERE.glob('*.py'))}
    hashes.update({name:hashlib.sha256(data).hexdigest() for name,data in sources.items()})
    hashes['replay.json'] = REFERENCE_HASH
    return sources, [path.stem for path in generated], hashlib.sha256(
        json.dumps(hashes,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def compile_module(name, folder, env, log):
    return checked(CHECKER + ['-o',name+'.olean',name+'.lean'],folder,env,log)


def prepare_common(sources, roots, folder, env, log):
    compiled = set()
    def visit(module):
        if module in compiled:
            return
        name = module+'.lean'
        contents = sources[name]
        for dep in re.findall(rb'^(?:public )?import (\w+)', contents, re.MULTILINE):
            child = dep.decode()
            if child+'.lean' in sources:
                visit(child)
        (folder/name).write_bytes(contents)
        compile_module(module, folder, env, log)
        checked(['leanchecker','-v',module],folder,env,log)
        compiled.add(module)
    for name in roots:
        visit(name)
    return sorted(compiled)


def audit_binding(stdout, decl):
    line = re.search(r"'"+re.escape(decl)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", stdout)
    if not line:
        raise ValueError('Missing Lean axiom report for ' + decl)
    axioms = sorted(a.strip() for a in (line.group(1) or '').split(',') if a.strip())
    if not set(axioms) <= ALLOWED_AXIOMS:
        raise ValueError((decl, axioms))
    return axioms


def valid_previous(folder, row, fingerprint):
    try:
        item = json.loads((folder/'verified.json').read_text())
        source = folder/'lean-sources.tar.gz'
        seeded=item.get('evidence_kind')=='checked-in'
        if seeded:
            declaration=f'WitegRow{row["w"]}.rejected'
            extras=item['seed_receipt_sha256']==sha(folder/'seed-receipt.json')
        else:
            declaration=f'WitegCertified.row{row["w"]}'
            extras=(item['slab_commands_sha256']==sha(folder/'slab-commands.jsonl') and
                    item['slab_axioms_sha256']==sha(folder/'slab-axioms.json'))
        return (extras and item['status'] == 'verified' and item['row'] == row and
                item['mode'] == ('sixHoles' if row['group'] else 'ordinary') and
                item['inputs_sha256'] == fingerprint and item['lean'] == VERSION and
                item['binding'] == binding(row) and item['declaration'] == declaration and
                set(item['axioms']) <= ALLOWED_AXIOMS and
                item['source_archive_sha256'] == sha(source) and
                item['commands_sha256'] == sha(folder/'commands.jsonl'))
    except (KeyError, ValueError, OSError):
        return False


def binding(row):
    mode='sixHoles' if row['group'] else 'ordinary'
    return f'(WitegForest.searchMode {row["w"]} 53 .{mode}).unresolved = 0'


def check_row(row, work, folder, common, fingerprint, shared_env, jobs):
    w=row['w']
    folder.mkdir(parents=True,exist_ok=True)
    log=folder/'commands.jsonl'
    log.write_text('')
    env=dict(shared_env, LEAN_PATH=os.pathsep.join([str(work),str(common)]))
    target='WitegRejectedSlabs'+str(w)
    trace=work/'trace.json'
    args=[sys.executable,str(HERE/'trace.py'),str(w),str(trace)]
    if row['group']:
        args.append('--refined')
    checked(args,work,env,log)
    data=json.loads(trace.read_text())
    nodes=data['nodes']
    if (data['config']['w'] != w or data['e'] != 53 or data['config']['residue'] != bool(row['group']) or
        [len(nodes),sum(t['kind']=='upper' for t in nodes),sum(t['kind']=='lower' for t in nodes)] !=
        [row['visited'],row['upper'],row['lower']]):
        raise ValueError('Trace counts or base differ from registered reference')
    for generator in ['generate_slabs.py','catalog.py','gen_row.py']:
        checked([sys.executable,str(HERE/generator),str(trace),str(work)],work,env,log)
    checked([sys.executable,str(HERE/'build_slabs.py'),target,'--jobs',str(jobs)],work,env,log)
    (folder/'slab-commands.jsonl').write_bytes((work/(target+'-commands.jsonl')).read_bytes())
    checked([sys.executable,str(HERE/'audit_slabs.py'),target],work,env,log)
    shutil.copyfile(work/(target+'-axioms.json'),folder/'slab-axioms.json')
    for prefix in ['WitegRejectedConfig','WitegRejectedCaps','WitegRejectedRow']:
        name=prefix+str(w)
        compile_module(name,work,env,log)
        checked(['leanchecker','-v',name],work,env,log)
    module='WitegBoundRow'+str(w)
    decl='WitegCertified.row'+str(w)
    signature=binding(row)
    (work/(module+'.lean')).write_text(
        f'module\npublic import WitegRejectedRow{w}\n@[expose] public section\n'
        f'theorem {decl} : {signature} := WitegRow{w}.rejected\n#print axioms {decl}\n')
    axioms=audit_binding(compile_module(module,work,env,log),decl)
    checked(['leanchecker','-v',module],work,env,log)
    archive=folder/'lean-sources.tar.gz'
    files={file.name:file.read_bytes() for place in [common,work] for file in sorted(place.glob('*.lean'))
           if not file.name.endswith('Audit.lean')}
    ordered=[]
    def order(name):
        if name in ordered:
            return
        for imported in re.findall(rb'^(?:public )?import (\w+)', files[name+'.lean'], re.MULTILINE):
            dependency=imported.decode()
            if dependency+'.lean' in files:
                order(dependency)
        ordered.append(name)
    order(module)
    manifest=dict(lean='4.33.1',commit='819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
                  target=module,declaration=decl,binding=signature,order=ordered,
                  sha256={name+'.lean':hashlib.sha256(files[name+'.lean']).hexdigest() for name in ordered})
    archive_files={name+'.lean':files[name+'.lean'] for name in ordered}
    archive_files['manifest.json']=(json.dumps(manifest,indent=2)+'\n').encode()
    with archive.open('wb') as output, gzip.GzipFile(fileobj=output,mode='wb',filename='',mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode='w') as tar:
            for name,data in sorted(archive_files.items()):
                info=tarfile.TarInfo(name)
                info.size=len(data)
                tar.addfile(info,io.BytesIO(data))
    result=dict(status='verified', row=row, research_commit=os.environ.get('GITHUB_SHA'),
                session=os.environ.get('SWARM_SESSION_ID'), mode='sixHoles' if row['group'] else 'ordinary',
                binding=signature, declaration=decl, axioms=axioms, inputs_sha256=fingerprint, lean=VERSION,
                trace_sha256=sha(trace), source_archive_sha256=sha(archive), commands_sha256=sha(log),
                slab_commands_sha256=sha(folder/'slab-commands.jsonl'), slab_axioms_sha256=sha(folder/'slab-axioms.json'))
    save_json(folder/'verified.json',result)
    return result


def run_shard(args, selected):
    groups=split_shards(selected,min(args.shards,len(selected)))
    if not 0 <= args.shard < len(groups):
        raise ValueError('Invalid shard index')
    rows=groups[args.shard]
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    sources, roots, fingerprint=get_inputs()
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if version != VERSION:
        raise ValueError('Unexpected Lean version: '+version)
    env=dict(os.environ, LEAN_NUM_THREADS='1')
    save_json(out/'selection.json',dict(rows=rows,shard=args.shard,shards=len(groups),
                                        inputs_sha256=fingerprint,lean=version))
    if args.resume and args.resume.is_dir():
        selected_by_base={r['w']:r for r in rows}
        for proof in args.resume.rglob('verified.json'):
            if not proof.parent.name.isdecimal():
                continue
            row=selected_by_base.get(int(proof.parent.name))
            if row and valid_previous(proof.parent,row,fingerprint):
                destination=out/str(row['w'])
                destination.mkdir(exist_ok=True)
                for name in ['verified.json','commands.jsonl','slab-commands.jsonl','slab-axioms.json','lean-sources.tar.gz','seed-receipt.json']:
                    if (proof.parent/name).is_file():
                        shutil.copyfile(proof.parent/name, destination/name)
    if not args.no_seeds:
        for row in rows:
            folder=out/str(row['w'])
            if not valid_previous(folder,row,fingerprint):
                restore(row,args.seed_dir,folder,fingerprint,version,sources)
    failures=[]
    with TemporaryDirectory(prefix='direct-common-') as base:
        common=Path(base)
        shared=dict(env,LEAN_PATH=str(common))
        log=out/'common-commands.jsonl'
        log.write_text('')
        todo=[row for row in rows if not valid_previous(out/str(row['w']),row,fingerprint)]
        if todo:
            prepare_common(sources,roots,common,shared,log)
        for row in todo:
            folder=out/str(row['w'])
            folder.mkdir(parents=True,exist_ok=True)
            (folder/'verified.json').unlink(missing_ok=True)
            try:
                with TemporaryDirectory(prefix='direct-row-') as dst:
                    check_row(row,Path(dst),folder,common,fingerprint,shared,args.jobs)
                (folder/'failure.json').unlink(missing_ok=True)
                print('verified',row['w'],flush=True)
            except (OSError,RuntimeError,ValueError,KeyError) as ex:
                failures.append(row['w'])
                save_json(folder/'failure.json',dict(status='failed',row=row,error=str(ex)))
                print('failed',row['w'],str(ex),file=sys.stderr,flush=True)
    verified=[r['w'] for r in rows if valid_previous(out/str(r['w']),r,fingerprint)]
    save_json(out/'shard.json',dict(verified=verified,failed=failures,expected=len(rows),
                                    inputs_sha256=fingerprint,shard=args.shard,shards=len(groups)))
    if len(verified)!=len(rows):
        raise SystemExit(1)


def summarize(args, selected):
    expected={row['w']:row for row in selected}
    _,_,fingerprint=get_inputs()
    rows={}
    for item in sorted(args.artifacts.rglob('verified.json')):
        record=json.loads(item.read_text())
        w=record['row']['w']
        if w not in expected or w in rows or not valid_previous(item.parent,expected[w],fingerprint):
            raise ValueError('Duplicate, invalid, or unexpected row receipt for '+str(w))
        rows[w]={key:record[key] for key in ['row','binding','axioms','trace_sha256','source_archive_sha256','evidence_kind'] if key in record}
    missing=sorted(expected.keys()-rows.keys())
    args.out.mkdir(parents=True,exist_ok=True)
    save_json(args.out/'summary.json',dict(verified_rows=len(rows),expected_rows=len(expected),missing=missing,
                                          inputs_sha256=fingerprint,lean=VERSION,
                                          rows=[rows[w] for w in sorted(rows)]))
    if missing:
        raise SystemExit(f'{len(missing)} requested rows are missing')


def main():
    parser=argparse.ArgumentParser()
    modes=parser.add_subparsers(dest='mode',required=True)
    for mode in ['plan','check','summarize']:
        p=modes.add_parser(mode)
        p.add_argument('--start',type=int,default=0)
        p.add_argument('--count',type=int,default=0,help='Zero selects the remaining catalog.')
        p.add_argument('--bases',default='')
        if mode!='summarize':
            p.add_argument('--shards',type=int,default=64)
        if mode=='check':
            p.add_argument('--shard',type=int,default=0)
            p.add_argument('--jobs',type=int,default=2)
            p.add_argument('--resume',type=Path)
            p.add_argument('--seed-dir',type=Path,default=FOREST.parent)
            p.add_argument('--no-seeds',action='store_true')
            p.add_argument('--out',type=Path,required=True)
        if mode=='summarize':
            p.add_argument('--artifacts',type=Path,required=True)
            p.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    selected=choose(reference_rows(),args.start,args.count,args.bases)
    if args.mode=='plan':
        groups=split_shards(selected,min(args.shards,len(selected)))
        print(json.dumps({'include':[{'shard':i} for i in range(len(groups))]},separators=(',',':')))
    elif args.mode=='check':
        if not 1<=args.jobs<=8:
            parser.error('Use between one and eight local Lean workers')
        run_shard(args,selected)
    else:
        summarize(args,selected)


if __name__=='__main__':
    main()
