from pathlib import Path
import json,sys,collections
def far(d,z):
    a,b=0,z
    for _ in range(2*d-1):a,b=b,(a>>1)^(a|b)
    return b&1
def run(d,K,cap):
    ms=1<<(d-1)
    if far(d,ms):return ['dead',0]
    states={ms>>1};seen={frozenset(states):0}
    for k in range(1,K+1):
        nxt={y>>1 for z in states for y in [z,z|ms] if not far(d,y)}
        if not nxt:return ['dead',k]
        if len(nxt)>cap:return ['unresolved',k]
        f=frozenset(nxt)
        if f in seen:return ['infinite',k,seen[f],len(nxt)]
        states=nxt;seen[f]=k
    return ['unresolved',K,len(states)]
if __name__=='__main__':
    all={}
    for d in range(1,int(sys.argv[1])+1):
        all[d]=run(d,int(sys.argv[2]),int(sys.argv[3]))
        if all[d][0]!='dead': print(d,all[d],flush=True)
        if d%64==0: Path(sys.argv[4]).write_text(json.dumps(all)+'\n');print('through',d,flush=True)
    Path(sys.argv[4]).write_text(json.dumps(all)+'\n')
