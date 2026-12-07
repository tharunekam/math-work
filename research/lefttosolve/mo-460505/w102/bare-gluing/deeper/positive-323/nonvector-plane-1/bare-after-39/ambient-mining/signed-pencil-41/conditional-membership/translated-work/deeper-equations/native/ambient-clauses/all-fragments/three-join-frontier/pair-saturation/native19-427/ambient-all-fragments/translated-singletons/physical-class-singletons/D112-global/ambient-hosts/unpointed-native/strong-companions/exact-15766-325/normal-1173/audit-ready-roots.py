"""Independently verify finished physical roots on arrival and retain an atomic per-root replay record."""
import concurrent.futures as cf
import hashlib,json,subprocess,sys,time
from pathlib import Path
p=Path(__file__).resolve().parent;ref=p.parent/'verified-15766/check-preorder.mjs'
hosts=set(map(int,sys.argv[1:]));coords=json.loads((p/'signed-coordinates.json').read_bytes())
todo={int(i) for i,row in coords.items() if row['host'] in hosts}
inputs=[p.parents[2]/'restored-native-pilot/full-unpointed.txt',p.parents[1]/'native-new-short/constraints.txt',p.parents[1]/'native-new-short/signed-families.txt']
def run(i):
    path=p/str(i);record=path/'node-independent.json'
    m=json.loads((path/'proof.json').read_bytes())
    j=json.loads(subprocess.check_output(['node',ref,*inputs,path/'full.bin',str(i)]))
    assert m['raw_sha256']==j['preorder_sha256']==hashlib.sha256((path/'full.bin').read_bytes()).hexdigest()
    assert m['direct_cpp_replay']['empty_groups']==j['empty_mandatory_domains'] and m['size']==j['nodes']
    blob={'id':i,**j};temp=path/'node-independent.tmp';temp.write_text(json.dumps(blob)+'\n');temp.replace(record)
    print('verified',i,j['nodes'],j['empty_mandatory_domains'],flush=True)
with cf.ThreadPoolExecutor(max_workers=3) as workers:
    pending={}
    while todo or pending:
        for fut in list(pending):
            if fut.done():fut.result();del pending[fut]
        done={i for i in todo if (p/str(i)/'node-independent.json').is_file()};todo-=done
        ready=[i for i in sorted(todo) if (p/str(i)/'proof.json').is_file()]
        ready.sort(key=lambda i: ([111334,1205,1208].index(coords[str(i)]['host']),i))
        for i in ready[:3-len(pending)]:pending[workers.submit(run,i)]=i;todo.remove(i)
        if todo or pending:time.sleep(2)
