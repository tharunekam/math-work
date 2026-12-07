from pathlib import Path
import gzip,json,shutil,subprocess,sys
p=Path(__file__).resolve().parent;q=p/'saved'
L=int(sys.argv[1]);stem=sys.argv[2];keys=list(map(int,sys.argv[3:])) or [12,10,4,13,11,14]
rows=[json.loads((q/f'fixed-law-seed-{k}.json').read_text()) for k in keys]
log=(q/f'conditional-{stem}-{L}.log').read_text().split();assert log[3]=='0' and log[0]=='summary'
with (q/f'fixed-conditional-{stem}-{L}.unproved').open('wb') as err,subprocess.Popen([str(p/'fixed-law51')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=err) as z:
 def line(a):z.stdin.write((' '.join(map(str,a))+'\n').encode())
 line([L,len(rows)])
 for a in rows:
  assert a['profileScale']==1
  line([a['n'],len(a['groups']),a['base']]);line(a['seg']);line(a['w'])
  for r in a['all']:line(r)
 with gzip.open(q/f'conditional-{stem}-{L}.out.gz','rb') as src:shutil.copyfileobj(src,z.stdin)
 z.stdin.close();vals=list(map(int,z.stdout.read().split()));status=z.wait()
 assert vals[0]==int(log[2]) and sum(vals[3:])+vals[1]==vals[0] and (status==0)==(vals[1]==0)
 receipt=dict(n=51,L=L,enumeration=log,anchors=keys,seen=vals[0],unproved=vals[1],positiveLogFloor=vals[2],unit=10**7,counts=vals[3:])
 (q/f'fixed-conditional-{stem}-{L}.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n');print(receipt,flush=True)
