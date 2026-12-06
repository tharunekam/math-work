#!/usr/bin/env python3
"""Extract only positive capacity traces from pinned D33 native-forest leaf records."""
import argparse
import json
import subprocess
from pathlib import Path


def fields(node):
    if isinstance(node, dict):
        if node.get('reason') == 'capacity' and isinstance(node.get('fragment'), int) and node.get('trace'):
            yield node
        else:
            for value in node.values():
                yield from fields(value)
    elif isinstance(node, list):
        for value in node:
            yield from fields(value)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('git_dir',type=Path)
    p.add_argument('commit')
    p.add_argument('out',type=Path)
    p.add_argument('directories',nargs='+')
    args=p.parse_args()
    git=['git','--git-dir='+str(args.git_dir)]
    for directory in args.directories:
        if not directory.startswith('research/lefttosolve/mo-460505/w102/') or not directory.endswith(('/records','/after-153')):
            raise ValueError('Unexpected native-forest directory')
    blob_paths={}
    for directory in args.directories:
        tree=subprocess.check_output(git+['ls-tree','-r',args.commit+':'+directory],text=True)
        for entry in tree.splitlines():
            meta,path=entry.split('\t');mode,kind,sha=meta.split()
            if kind=='blob' and path.endswith('.json'):
                blob_paths[sha]=directory+'/'+path
    prior=set()
    if args.out.exists():
        for row in args.out.read_text().splitlines():
            prior.add(json.loads(row)['blob'])
    available=subprocess.run(git+['--no-lazy-fetch','cat-file','--batch-check=%(objectname) %(objecttype)'],input=''.join(q+'\n' for q in blob_paths),text=True,capture_output=True,check=True)
    local={item.split()[0] for item in available.stdout.splitlines() if item.endswith(' blob')}
    done=args.out.with_suffix('.observed')
    if done.exists():prior.update(done.read_text().split())
    with args.out.open('a',buffering=1) as records,done.open('a',buffering=1) as observed:
        for sha,path in sorted(blob_paths.items(),key=lambda e:(e[0] not in local,e[1])):
            if sha in prior:continue
            run=subprocess.run(git+['cat-file','blob',sha],capture_output=True)
            if run.returncode:continue
            data=json.loads(run.stdout);leaves=list(fields(data))
            for leaf in leaves:
                record={'blob':sha,'file':path,'fragment':leaf['fragment'],'trace':leaf['trace']}
                print(json.dumps(record,separators=(',',':')),file=records)
            print(sha,file=observed)
    print(json.dumps({'pinned_files':len(blob_paths),'available_before':len(local),'previous_ids':len(prior)}))


if __name__=='__main__':
    main()
