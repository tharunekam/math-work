"""Verify that each archived kernel input and receipt is present in an immutable Git tree."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from stock_replay import read_imports

BASE=Path('research/math-fleet/workers/w47/runs/a154258/bit-prefix/thirty-million')
def git_blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--git',required=True,type=Path)
    ap.add_argument('--pin',required=True)
    ap.add_argument('--public-build',required=True,type=Path)
    ap.add_argument('--mathlib-build',required=True,type=Path)
    ap.add_argument('--local',required=True,type=Path)
    ap.add_argument('--first',required=True,type=int)
    ap.add_argument('--last',required=True,type=int)
    ap.add_argument('--join',required=True)
    ap.add_argument('--terminal',required=True)
    ap.add_argument('--baseline-manifest',type=Path)
    ap.add_argument('--baseline-dir',type=Path)
    ap.add_argument('--output',required=True,type=Path)
    args=ap.parse_args()
    def git(*cmd):
        return subprocess.check_output(['git','-C',str(args.git),*cmd])
    assert git('rev-parse',args.pin).decode().strip()==args.pin
    rows=git('ls-tree','-r','-z',args.pin,'--',str(BASE.parents[1])).split(b'\0')
    files={}
    for row in filter(None,rows):
        head,path=row.split(b'\t',1)
        files[path.decode()]=head.split()[2].decode()
    def check(local,relative):
        raw=local.read_bytes()
        path=str((BASE/relative).as_posix())
        actual=git_blob(raw)
        assert files.get(path)==actual,(path,actual,files.get(path))
        return actual
    receipts=args.local/'public-receipts'
    observed={}
    archives=[]
    def verify_modules(key):
        p=receipts/(key+'.json')
        archival=check(p,Path('public-receipts')/p.name)
        doc=json.loads(p.read_text(encoding='utf-8'))
        modules=doc if isinstance(doc,list) else doc['modules']
        for m in modules:
            assert m['exit_code']==0
            name=m['module']
            path=args.public_build/(name+'.lean')
            blob=check(path,Path('public')/path.name)
            assert hashlib.sha256(path.read_bytes()).hexdigest()==m['source_sha256'],name
            observed[name]=blob
        return doc,{'receipt':p.name,'git_blob':archival,'modules':len(modules)}
    _,common=verify_modules('common')
    pos=args.first
    while pos<=args.last:
        doc,row=verify_modules(str(pos))
        assert doc['interval']['start']==pos
        assert 'covers_inputs' in doc['modules'][-1]['stdout']
        pos=doc['interval']['end']+1
        archives.append(row)
    assert pos==args.last+1
    _,join=verify_modules(args.join)
    endpoint=args.terminal
    terminal=receipts/(endpoint+'.json')
    terminal_sha=check(terminal,Path('public-receipts')/terminal.name)
    t=json.loads(terminal.read_text(encoding='utf-8'))
    final=args.mathlib_build/(endpoint+'.lean')
    source=check(final,Path('mathlib')/final.name)
    assert t['source_sha256']==hashlib.sha256(final.read_bytes()).hexdigest()
    assert t['exit_code']==0 and 'represent_' in t['stdout']
    chain=''.join(k+' '+v+'\n' for k,v in sorted(observed.items()))
    summary=dict(source_pin=args.pin,source_tree=git('rev-parse',args.pin+'^{tree}').decode().strip(),lean=t['lean'],
       formal_conjectures='9097e2f90e66d2f6244209cb1c07f7120d17ec53',mathlib='0df444a360eaa60ab8c11dca51a86af692955474',
       upstream_signature_reference='307f00f744d443544c949572c263feb0b5aca087',original_range=t['range'],original_inputs=t['count'],
       certified_range=[args.first,args.last],certified_segment_count=len(archives),distinct_segment_and_join_sources=len(observed),
       sorted_module_git_blob_digest=hashlib.sha256(chain.encode()).hexdigest(),terminal_source_blob=source,
       terminal_receipt_blob=terminal_sha,terminal_check=t,common=common,join=join,segments=archives)
    if args.baseline_manifest:
        baseline={m['module']:m for m in json.loads(args.baseline_manifest.read_bytes())['modules']}
        transitive={}
        def visit(name):
            if name in transitive or name.split('.')[0] in {'Init','Std','Lean','Mathlib'}:
                return
            relative=Path(*name.split('.')).with_suffix('.lean')
            candidates=[(args.mathlib_build/relative,BASE/'mathlib'/relative),
                        (args.public_build/relative,BASE/'public'/relative)]
            if name in baseline:
                registered=Path(baseline[name]['repository_path'])
                if args.baseline_dir:
                    candidates.append((args.baseline_dir/relative,registered))
                candidates.append((args.git/registered,registered))
            actual,registered=next(((f,p) for f,p in candidates if f.is_file()),(None,None))
            assert actual is not None,name
            data=actual.read_bytes()
            blob=git_blob(data)
            if files.get(registered.as_posix()) != blob:
                # The original extremal witnesses were published under sharp-replay.
                original = BASE / 'sharp-replay' / relative
                assert files.get(original.as_posix()) == blob,(name,registered,blob)
                registered = original
            if name in baseline:
                assert hashlib.sha256(data).hexdigest()==baseline[name]['source_sha256'],name
            transitive[name]=[registered.as_posix(),blob]
            for dependency in read_imports(data.decode('utf-8')):
                visit(dependency)
        visit(args.terminal)
        summary['transitive_source_count']=len(transitive)
        summary['transitive_baseline_sources']=len(set(transitive).intersection(baseline))
        summary['transitive_source_blob_sha256']=hashlib.sha256(
            ''.join(f'{name} {path} {blob}\n' for name,(path,blob) in sorted(transitive.items())).encode()).hexdigest()
    args.output.write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
    print(len(archives),len(observed),terminal_sha)
if __name__=='__main__':
    main()
