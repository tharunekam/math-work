"""Check complete scoped batches and preserve an independent physical proof per exclusion."""
import argparse,base64,hashlib,importlib.util,json,os,subprocess,tempfile,zlib
from collections import Counter
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit',HERE/'replay-row-projection.py')
audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)
p=argparse.ArgumentParser()
for name in ('projector','triple_scan','geometry45','restored','short_domain','checkpoints'):p.add_argument(name,type=Path)
p.add_argument('--begin',type=int,required=True);p.add_argument('--end',type=int,required=True)
a=p.parse_args();a.checkpoints.mkdir(parents=True,exist_ok=True)
source=json.loads((a.short_domain/'signed850-complete-double-pencil.json').read_text())
raw=zlib.decompress(base64.b64decode(source['rows_zlib_base64']))
assert hashlib.sha256(raw).hexdigest()=='268906b0a26b1a9b1d270db4359f42030176a2393d04a0b233093aed57c8b1ff'
rows=json.loads(raw);freq=Counter(r['t850']for r in rows)
domain=sorted(i for i,_ in source['bounded_passes']if freq[rows[i]['t850']]!=1)
assert len(domain)==224 and 0<=a.begin<=a.end<=224
geometry=hashlib.sha256(a.geometry45.read_bytes()).hexdigest()
assert geometry=='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323'
for n in range(a.begin,a.end):
    rowid=domain[n];row=rows[rowid];t=row['t850'];k=row['prior'];checkpoint=a.checkpoints/f'{n:03}-row-{rowid:03}.json'
    if checkpoint.exists():
        r=json.loads(checkpoint.read_bytes())
        assert (r['position'],r['row'],r['case'])==(n,rowid,row) and r['verified'] and r['status'] in ('bounded','excluded')
        continue
    with tempfile.TemporaryDirectory(dir=a.checkpoints) as tmp:
        tmp=Path(tmp);second=tmp/'second.tsv';flags=tmp/'projected.bin'
        second.write_text(''.join(f'{d} {s}\n' for d,s in row['table']))
        cmd=[a.projector,a.geometry45,a.restored/f'classes-{k}.bin',a.restored/f'flags-{k}.bin',a.restored/f'first-{k}.tsv',second,flags]
        run=subprocess.run(cmd,text=True,capture_output=True,env={**os.environ,'MALLOC_ARENA_MAX':'1'})
        rec=dict(position=n,row=rowid,case=row,verified=False)
        if run.returncode:
            if 'pencil capacity' not in run.stderr:raise RuntimeError(f'projection returned {run.returncode}: {run.stderr}')
            rowfile=tmp/'row.json';rowfile.write_text(json.dumps(row))
            w=subprocess.run(['node','--max-old-space-size=200',HERE/'replay-updated-capacity.mjs',a.geometry45,a.restored/f'flags-{k}.bin',a.restored/f'first-{k}.tsv',rowfile],text=True,capture_output=True,check=True)
            rec.update(status='excluded',reason='capacity',witness=json.loads(w.stdout))
        else:
            out=run.stdout.splitlines();rec['projection']=out
            if out[-1].startswith('conflict '):
                if not any(line.startswith('literal ') for line in out):
                    traced=subprocess.run(cmd,check=True,text=True,capture_output=True,env={**os.environ,'W102_TRACE':'1','MALLOC_ARENA_MAX':'1'}).stdout.splitlines()
                    assert traced[-1]==out[-1]
                    out=traced;rec['projection']=traced
                proof=audit.restore_path(a.restored,a.geometry45,row,out)
                rec.update(status='excluded',reason='class_path',proof=proof)
            else:
                assert out[-1].startswith('consistent ')
                b=flags.read_bytes();rec['physical_sha256']=hashlib.sha256(b).hexdigest()
                excess=int(out[-1].split()[-1])
                if excess>=0:
                    pts=[x for x in range(2187)if b[excess*2187+x]==1];assert len(pts)>27
                    rec.update(status='excluded',reason='capacity27',fragment=excess,points=pts[:28])
                else:
                    q=subprocess.run([a.triple_scan,a.geometry45,a.restored/f'first-{k}.tsv',second,flags],text=True,capture_output=True,check=True)
                    translated=q.stdout.splitlines();_,_,T,_=audit.build_state(a.restored,a.geometry45,row)
                    result,implications=audit.verify_translates(b,T,translated)
                    rec.update(status=result,reason='translated_planes',comparisons=translated,required_lines=implications)
        rec['verified']=True;stage=tmp/'result.json';stage.write_text(json.dumps(rec,separators=(',',':'))+'\n');stage.replace(checkpoint)
        print(n,rowid,t,rec['status'],rec['reason'],flush=True)
