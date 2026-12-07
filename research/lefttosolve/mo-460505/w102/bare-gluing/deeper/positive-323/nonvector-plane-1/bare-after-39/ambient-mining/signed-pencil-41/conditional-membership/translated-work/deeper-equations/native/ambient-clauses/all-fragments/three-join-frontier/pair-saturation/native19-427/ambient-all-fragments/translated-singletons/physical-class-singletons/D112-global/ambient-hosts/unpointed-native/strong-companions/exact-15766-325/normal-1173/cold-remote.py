"""Fetch the committed Git tree and its physical certificates into an empty database, and rebuild all raw preorders."""
import base64,hashlib,json,subprocess,sys,tempfile,zlib
from pathlib import Path
p=Path(__file__).resolve().parent;host,pin=sys.argv[1:3];assert len(pin)==40 and all(c in '0123456789abcdef' for c in pin)
plan=json.loads((p/f'git-plan-{host}.json').read_bytes());paths=plan['paths']
with tempfile.TemporaryDirectory(prefix='w102-1173-fetch-') as tmp:
    db=Path(tmp)/'objects.git';subprocess.run(['git','init','--bare','-q',db],check=True)
    def git(*args,data=None):return subprocess.check_output(['git','--git-dir='+str(db),*args],input=data)
    git('remote','add','origin','https://github.com/tharunekam/math-work.git')
    git('fetch','--depth=1','--filter=blob:none','--no-tags','origin',pin)
    assert git('rev-parse',pin+'^{tree}').decode().strip()==plan['tree']
    records=git('ls-tree','-z','-r',pin,'--',*paths).split(b'\0')
    selected={}
    for item in filter(None,records):
        header,path=item.split(b'\t');mode,typ,sha=header.decode().split();assert (mode,typ)==('100644','blob')
        selected[path.decode()]=sha
    assert selected==paths
    git('fetch','--no-tags','--no-write-fetch-head','--recurse-submodules=no','--stdin','origin',data=''.join(x+'\n' for x in selected.values()).encode())
    files={}
    for name,sha in selected.items():
        by=git('cat-file','blob',sha);assert hashlib.sha1(f'blob {len(by)}\0'.encode()+by).hexdigest()==sha
        files[name.split('/normal-1173/',1)[1]]=by
    def sha(b):return hashlib.sha256(b).hexdigest()
    counts={}
    for name,by in files.items():
        if not name.startswith('proofs/') or not name.endswith('/proof.json'):continue
        m=json.loads(by);pieces=[]
        for arc in m['pieces']:
            data=base64.b64decode(files[arc['path'].removeprefix('normal-1173/')]);assert sha(data)==arc['sha256'];pieces.append(data)
        blob=b''.join(pieces);assert sha(blob)==m['zlib_sha256'];raw=zlib.decompress(blob)
        assert sha(raw)==m['raw_sha256'] and len(raw)==m['size'];counts[m['original_id']]=len(raw)
    if host.endswith('-cpp'):
        report=json.loads(files[f'host-{host}.json']);assert sorted(counts)==sorted(row['original_id'] for row in report['independent_cpp_roots']) and sum(counts.values())==report['decisions']
    elif host not in ['complete','first-complete']:
        report=json.loads(files[f'host-{host}-complete.json']);assert sorted(counts)==sorted(report['original_marks']) and sum(counts.values())==report['decisions']
    aggregate=0
    if host=='first-complete':
        theorem=json.loads(files['signed-obstruction-first-complete.json'])
        assert theorem['unresolved_original_marks']==[] and len(set(theorem['all_83_original_ids']))==83
        assert (theorem['complete_dfs_nodes'],theorem['complete_empty_domains'])==(65775683,35329966)
        aggregate=theorem['complete_dfs_nodes']
    if host=='complete':
        theorem=json.loads(files['complete-83.json']);assert theorem['open_prefixes']==[] and len(theorem['original_marks'])==83
        assert sum(x['nodes'] for x in theorem['original_marks'])==theorem['total_checked_nodes']
        aggregate=theorem['total_checked_nodes']
    result={'checked_aggregate_nodes':aggregate,'pin':pin,'host':host,'tree':plan['tree'],'public_data_blobs_fetched':len(selected),'preorders_rebuilt':counts,'verified_nodes':sum(counts.values())}
    (p/f'public-readback-{host}.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
