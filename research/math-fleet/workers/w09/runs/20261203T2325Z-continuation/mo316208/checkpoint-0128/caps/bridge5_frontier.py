from bridge_cap import *
p=argparse.ArgumentParser();p.add_argument('--radius',type=int,default=18);p.add_argument('--arity',type=int,default=5);p.add_argument('--max-k',type=int,default=7);p.add_argument('--seed',type=int,default=1);p.add_argument('--seconds',type=int,default=10);p.add_argument('--cap',type=int,default=800000);p.add_argument('--window',type=int,default=14);p.add_argument('--partition',type=int,default=0);p.add_argument('--log',required=True);a=p.parse_args()
tiles=[]
for shape in tile_library(a.radius,a.arity):
 r=max(map(abs,shape))
 for sg in (1,-1):
    es=[(r+sg*d,r-sg*d) for d in shape];tiles.append((0,-1,slots_of(es),es,''))
for k in range(1,a.max_k+1):
 for fw in (True,False):
    u=3*k;es=bridge_edges(u,k,fw);tiles.append((1 if fw else 2,(int(fw)-u)%2,slots_of(es),es,''))
tiles.append((3,0,[(0,1)],[],'source'));tiles.append((4,1,[(0,0)],[],'sink'))
lines=[f'{len(tiles)} {a.seed} {a.seconds} {a.cap} {a.window} {a.partition}']
for t,par,ss,es,n in tiles:lines.append(' '.join(map(str,[t,par,len(ss),*(2*x+k for x,k in ss)])))
start=time.monotonic();z=iter(subprocess.run([str(HERE/'bridge5-frontier')],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True).stdout.splitlines())
for ln in z:
 w=ln.split()
 if w[0]=='RESULT':
    o=dict(radius=a.radius,arity=a.arity,max_k=a.max_k,seed=a.seed,partition=a.partition,expanded=int(w[1]),states=int(w[2]),meets=int(w[3]),max_displacement=int(w[4]),seconds=round(time.monotonic()-start,3))
    with open(a.log,'a')as f:print(json.dumps(o),file=f)
    print(o,flush=True);break
 C,cnt=map(int,w[1:]);es=[];ep={}
 for _ in range(cnt):
    side,v,t=map(int,next(z).split());typ,par,ss,rr,role=tiles[t]
    def cv(x):return x if x<0 else C+5-(x+v) if side else x+v
    if role:ep[role]=cv(0)
    else:es.extend((cv(i),cv(j)) for i,j in rr)
 src,snk=ep['source'],ep['sink']
 lows=[-min(p) for p in es if min(p)<0]
 if len(lows)!=len(set(lows)):continue
 exact_verify(C,es,src,snk,True)
 try:ports=strand_map(C,es,src,snk)
 except AssertionError:ports=None
 path=HERE/f'bridge5-frontier-match-{C}-{src}-{snk}.json';path.write_text(json.dumps(dict(C=C,source=src,sink=snk,edges=es,ports=ports),indent=2)+'\n')
 print('MATCH',path,ports,flush=True)
