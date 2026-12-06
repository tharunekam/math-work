import pathlib,re,subprocess,concurrent.futures,json
p=pathlib.Path('replays');p.mkdir(exist_ok=True); jobs=[];rows=[]
for f in sorted(pathlib.Path('logs').glob('*.exit'),key=lambda p:int(p.stem)):
 l=f.with_suffix('.log').read_text()
 if f.read_text().strip()!='0' or 'FINAL' not in l:continue
 row={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',l.splitlines()[-1])};rows.append(row)
 frames=re.findall(r'^UNKNOWN frame=(\d+)\n(.*?)^END$',l,re.M|re.S);assert len(frames)==row['unknown']
 for rank,coords in frames:
  target=p/f'{f.stem}-{rank}.txt';target.write_text(coords);jobs.append(target)
def run(f):
 with f.with_suffix('.log').open('w') as o,f.with_suffix('.err').open('w') as e:
  try:r=subprocess.run(['./replay',str(f),'1000000'],stdout=o,stderr=e,timeout=25).returncode
  except subprocess.TimeoutExpired:r=124
 f.with_suffix('.exit').write_text(str(r)+'\n')
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:list(ex.map(run,jobs))
print('completed domains',len(rows),'replay frames',len(jobs));print({k:sum(r[k] for r in rows) for k in ['tried','linebad','pass','failed','unknown','nodes','solved']});print('missing', sorted(set(range(1623))-{r['idx'] for r in rows}))
