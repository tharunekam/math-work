from pathlib import Path
import resource,time,subprocess,json,sys
p=Path(__file__).resolve().parent
r=int(sys.argv[1])
start=time.monotonic()
with (p/'input.txt').open() as f,(p/f'points-r{r}.json').open('w') as o:
    subprocess.run([str(p/'pair'),str(r),str(p/f'origins-r{r}.json'),'all'],stdin=f,stdout=o,check=True)
rec={'radius':r,'seconds':time.monotonic()-start,'max_rss_kb':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
(p/f'time-r{r}.json').write_text(json.dumps(rec)+chr(10))
print(rec,flush=True)
print(json.loads((p/f'origins-r{r}.json').read_text())[1:5])
