"""Use only nonnegative signed-feature inequalities and exact suffix maxima."""
from pathlib import Path
import gzip,json,subprocess,sys
p=Path(__file__).resolve().parent;q=p/'saved';L=int(sys.argv[1]);stem=sys.argv[2] if len(sys.argv)>2 else 'local';limit=int(sys.argv[3]) if len(sys.argv)>3 else 120000;visits=int(sys.argv[4]) if len(sys.argv)>4 else 18000000
s=json.loads(gzip.decompress((q/f'features-{stem}-{L}.json.gz').read_bytes()));T=s['tests'];dirs=s['directions'];C=s['features'];n=s['n']
if not T:
 print('empty',L);sys.exit()
k=len(T[0]);elements=[f'{n} {L} {k}']
for i in range(1,n):
 for j in range(1,n):elements.append(' '.join(map(str,C[i][j] or [0]*k)))
edge=stem.startswith('edge');rewards=q/f'rewards-{stem if edge else "node"}-{L}.txt.gz'
if not rewards.exists():
 z=subprocess.run(['node','--max-old-space-size=100',str(p/('edge-rewards52.js' if edge else 'graph-rewards.js')),str(L)],cwd=p,capture_output=True,check=True)
 rewards.write_bytes(gzip.compress(z.stdout,mtime=0))
elements.append(gzip.decompress(rewards.read_bytes()).decode().strip())
elements.append(f'{len(T)} {len(dirs)}')
for v in T+dirs:elements.append(' '.join(map(str,v)))
binary=p/('conditional-edge' if edge else 'conditional-past')
with (q/f'conditional-{stem}-{L}.out.gz').open('wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as gz:
 z=subprocess.Popen([str(binary),str(limit),str(visits),str(q/f"rules-{L}.txt")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 import threading
 buf=('\n'.join(elements)+'\n').encode()
 def send():
  z.stdin.write(buf);z.stdin.close()
 feeder=threading.Thread(target=send);feeder.start()
 while chunk:=z.stdout.read(65536):gz.write(chunk)
 receipt=z.stderr.read();feeder.join();status=z.wait()
(q/f'conditional-{stem}-{L}.log').write_bytes(receipt)
print(L,stem,status,receipt.decode().strip(),flush=True);sys.exit(status)
