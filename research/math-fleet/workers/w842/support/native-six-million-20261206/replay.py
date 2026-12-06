import subprocess,time,json,hashlib,pathlib,datetime
p=pathlib.Path(__file__).resolve().parent
start=datetime.datetime.now(datetime.timezone.utc).isoformat(); t=time.monotonic()
with (p/'stdout.json').open('wb') as out,(p/'stderr.txt').open('wb') as err:
    r=subprocess.run(['node',str(p/'six-million.mjs')],cwd=p,stdout=out,stderr=err,timeout=120)
end=datetime.datetime.now(datetime.timezone.utc).isoformat(); elapsed=time.monotonic()-t
files={f:{'bytes':len((p/f).read_bytes()),'sha256':hashlib.sha256((p/f).read_bytes()).hexdigest()} for f in ['six-million.mjs','six-million.csv','expected.json','stdout.json','stderr.txt']}
rec={'source_commit':'9774c87a05b1dda36b491f89a84f861afc1aa2d3','node':subprocess.check_output(['node','--version'],text=True).strip(),'started_utc':start,'finished_utc':end,'elapsed_seconds':elapsed,'exit_code':r.returncode,'stdout_matches_expected':(p/'stdout.json').read_bytes()==(p/'expected.json').read_bytes(),'stderr_empty':(p/'stderr.txt').stat().st_size==0,'files':files}
(p/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
