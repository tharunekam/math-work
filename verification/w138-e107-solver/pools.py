"""Measure certificate sizes using shared pools of possible RUP antecedents."""
import gzip,sys,tempfile,math,collections
from pathlib import Path
from solve import VARS,ROWS
sys.path.insert(0,'research/math-fleet/workers/w93/replay')
from trim import trim_lrat
def info(path):
    with tempfile.NamedTemporaryFile() as f:
        f.write(gzip.decompress(path.read_bytes()));f.flush()
        vs,allrows,base,steps=trim_lrat(f.name)
    ids=base+[j for j,_,_ in steps];dense_id={v:i for i,v in enumerate(ids)}
    rows=[allrows[i-1][1] for i in base]+[c for _,c,_ in steps];used=sorted({abs(l) for row in rows for l in row});dense={v:i for i,v in enumerate(used)}
    return base,[[2*dense[abs(l)]+int(l>0) for l in row] for row in rows],[[dense_id[h] for h in hs] for _,_,hs in steps]

def delta(row):
    n=-1;out=[]
    for d in sorted(set(row)):out.append(d-n-1);n=d
    return out
def vcost(row):
    return min((sum(3+n.bit_length() for n in row),*[]),*((sum(1+b+(n>>b) for n in row),b) for b in range(2,12)))[0]
def data(path):
    b,rows,hints=info(path);lr=rows[len(b):]
    print('Base selector bytes',len(ROWS)/4,'learn mix',sum(vcost(delta(r)) for r in lr)/4+5*len(lr), 'learn combinatorial',sum(math.log2(math.comb(2*1040,len(r))) for r in lr)/4,flush=True)
    for group in (4,8,16,32,64,128,256,512,1024):
        pools=[set().union(*map(set,hints[i:i+group])) for i in range(0,len(hints),group)]
        m=sum(len(s) for s in pools); total=sum(vcost(delta(s)) for s in pools)
        print('group',group,'pools',len(pools),'total refs',m,'bytes (hex):',round(total/4),'mean pool size',m//len(pools),flush=True)
if __name__=='__main__':data(Path(sys.argv[1]))
