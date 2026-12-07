"""Generate retained original AP preorders for the disjoint seven untouched signed choices."""
import gzip,hashlib,json,shutil,subprocess,sys
from pathlib import Path
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def strict(db,guard,hints):
    known=set(guard)
    for j,n in enumerate(hints):
        row=db[n-1];assert not any(l in known for l in row)
        live=[l for l in row if -l not in known]
        if j+1==len(hints):assert not live
        else:assert len(live)==1;known.add(live[0])
def main():
    kernel,plan_file,dest,lane=sys.argv[1:];kernel,plan_file,dest=map(Path,[kernel,plan_file,dest]);lane=int(lane)
    plan=json.loads(plan_file.read_text());dest.mkdir(parents=True,exist_ok=True);scratch=dest.parent
    import runpy
    orig=runpy.run_path(str(kernel/'hosted-six.py'))['original']
    f=scratch/'original.cnf';orig(f);assert sha(f)==plan['original_sha256']
    db=[list(map(int,s.split()[:-1])) for s in f.read_text().splitlines()[1:]]
    all_guards=plan['children'];g=plan['guard'];order=plan['order']
    assert all_guards==[g+[-v for v in order[:j]]+[v] for j,v in enumerate(order)]
    strict(db+[[-v for v in s] for s in all_guards],g,plan['join_hints'])
    assert db[20313-1]==plan['positive_source_row']
    subprocess.run(['cc','-O3','-mpopcnt','-std=c11',str(kernel/'resume.c'),'-o',str(scratch/'resume')],check=True)
    subprocess.run(['c++','-O3','-std=c++17',str(kernel/'audit.cpp'),'-o',str(scratch/'audit')],check=True)
    blank=scratch/'empty.u16';blank.write_bytes(b'')
    for idx in plan['hosted_groups'][lane]:
        seed=all_guards[idx];pick=order[idx];assert idx<7
        root=dest/str(pick);root.mkdir(exist_ok=True);prior=blank;history=[]
        for depth,limit in enumerate([2500000,7500000,18000000]):
            dst=scratch/(str(pick)+'-'+str(depth)+'.u16')
            p=subprocess.run([str(scratch/'resume'),str(f),str(prior),str(dst),str(limit),*map(str,seed)],capture_output=True,text=True)
            assert p.returncode in [0,20],(p.returncode,p.stderr,p.stdout)
            with prior.open('rb') as a,dst.open('rb') as b:
                for chunk in iter(lambda:a.read(1<<20),b''):assert chunk==b.read(len(chunk))
            history.append({'preserved_prefix':sha(prior),'out':sha(dst),'added_budget':limit,'status':p.returncode,'stdout':p.stdout})
            if prior!=blank:prior.unlink()
            prior=dst
            if p.returncode==20:break
        a=json.loads(subprocess.check_output([str(scratch/'audit'),str(f),str(prior),*map(str,seed)]))
        assert a['nodes']*2==prior.stat().st_size and (not a['open'])==(p.returncode==20)
        gz=root/'original.u16.gz'
        with prior.open('rb') as inp,gz.open('wb') as out,gzip.GzipFile(fileobj=out,mode='wb',filename='',compresslevel=3,mtime=0) as z:shutil.copyfileobj(inp,z)
        raw=sha(prior);prior.unlink()
        r={'index':idx,'pick':pick,'guard':seed,'source_sha256':sha(f),'source_row':20313,'positive_original_cover':plan['join_hints'],'original_replay':a,'raw_sha256':raw,'compressed_sha256':sha(gz),'history':history,'complete':not a['open'],'parent_complete':False}
        (root/'receipt.json').write_text(json.dumps(r,indent=2)+'\n')
        print('W117_FIVE199',json.dumps({'index':idx,'pick':pick,'whole':r['complete'],'nodes':a['nodes'],'conflicts':a['conflicts'],'unresolved':len(a['open']),'raw_sha256':raw}),flush=True)
if __name__=='__main__':main()
