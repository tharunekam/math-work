"""Certify small raw-coordinate tiles over a composite modulus without factoring it."""
import hashlib, json, subprocess, sys
from collections import Counter
from pathlib import Path
def checked(modulus, cells, executable):
    freq=Counter(x%modulus for x in cells);roots=sorted(freq)
    packet=(str(len(roots))+'\n'+'\n'.join(map(str,roots))+'\n').encode()
    ret=subprocess.run([executable,str(modulus)],input=packet,capture_output=True,check=True)
    d=int(ret.stdout)
    rec={"mod":str(modulus),"root_count":len(roots),"sha256":hashlib.sha256(packet).hexdigest(),"gcd":str(d)}
    if d==1:
        rec['cap']=max(freq.values())
    else:
        assert 1<d<modulus and modulus%d==0
        rec['children']=[checked(u,cells,executable) for u in sorted(set((d,modulus//d)))]
        rec['cap']=max(child['cap'] for child in rec['children'])
    return rec
def run(T,modulus,h,g,first,count,executable):
    N,O,step,base,K,L=(2048,1024,6,3,8,12) if T==6144 else (729,729,12,6,8,8)
    f=[0,1]
    for i in range(2,max(T+2,step*O+12)): f.append((f[-1]+f[-2])%modulus)
    assert f[T:T+2]==[0,1]
    xx=[tuple(sorted(f[2*a+step*i] for i in range(O))) for a in range(base)]
    yy=[tuple(sorted(pow(f[2*b+step*j],2,modulus) for j in range(O))) for b in range(base)]
    reps_x=[xx.index(v) for v in xx];reps_y=[yy.index(v) for v in yy]
    assert h==reps_x[h] and g==reps_y[g]
    for index in range(first,first+count):
        a,b=divmod(index,L);assert 0<=a<K
        cells=[(u+v)%modulus for u in xx[h][a::K] for v in yy[g][b::L]]
        rec=checked(modulus,cells,executable)
        print(json.dumps({"T":T,"q":O,"h":h,"g":g,"x":reps_x,"y":reps_y,"index":index,"tiles":[K,L],"points":len(cells),"proof":rec},separators=(',',':')),flush=True)
if __name__=="__main__":
    T,h,g,first,count=map(int,sys.argv[1:6])
    info=json.loads(Path("primitive-tile-moduli.json").read_text());modulus=int(info[str(T)])
    run(T,modulus,h,g,first,count,str(Path(sys.argv[6]).resolve()))
