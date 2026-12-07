"""Join every complete physical contact spectrum to each newly reconstructed owner block."""
import gzip,json,os,pathlib,subprocess,sys,time
p=pathlib.Path(__file__).resolve().parent;folder=p/'extra-closure-20261207'
base=folder/'raw-00000.json.gz';meta=json.loads(gzip.decompress(base.read_bytes()))['summary']
env={**os.environ,'W101_OWNER_INDEX':str(base),'W101_SUPPORT_BLOCKS':str(folder),'W101_SEARCH_NAME':'new-161502-'}
for side in [518,530,562,574]:
 start,total=meta['sideRanges'][str(side)]
 stop=start+total
 chunks=[];pos=start
 while pos<stop:
  end=min((pos//1200+1)*1200,stop);chunks.append((pos,end));pos=end
 for small,big in chunks:
  offset=small-start;block=folder/f'raw-{small//1200*1200:05d}.json.gz'
  while not block.exists():time.sleep(10)
  for i,j in [(0,1550),(1550,2750),(2750,3100)]:
   out=p/'orientation-results'/f'new-161502-join-{side}-all-{i:04}-{j:04}-owners{offset:05}.json'
   if out.exists():
    prior=json.loads(out.read_bytes());assert prior['anchors']==big-small;continue
   cmd=[sys.executable,str(p/'match_new_anchors.py'),str(side),str(i),str(j),'--owners',str(offset),str(big-small)]
   result=subprocess.run(cmd,env=env,cwd=p,capture_output=True);assert result.returncode==0,result.stderr
   r=json.loads(out.read_bytes())
   print(side,offset,i,j,r['availableMultisetPairs'],r['allRawCoveredPairs'],r['searchNodes'],len(r['capped']),len(r['witnesses']),flush=True)
   if r['witnesses']:print('WITNESS',r['witnesses'],flush=True)
