"""Independent full scaling census using fixed-width floor-factorial recurrence."""
from array import array
import hashlib,json

def replay():
    b=22;mod=1<<b;mask=mod-1;J=array('I',[1])*mod
    for x in range(1,mod):J[x]=(J[x-1]*(x if x%2 else 1))&mask
    def limit(v):
        z=(v<<b)-1;unit=1
        while z:
            unit=unit*J[z&mask]&mask;z//=2
        return unit
    base=limit(1)
    masks=[];pending=[];count=0;near=0
    for u in range(1,65536,2):
        L=limit(u);diff=L-1
        if not diff:pending.append(u);continue
        first=(diff&-diff).bit_length()
        bits=0
        if L%4==3 and (u==1 or 2*u>18):bits|=2
        for s in range(2,first-1):
            if u<<s>18:bits|=1<<s
        h=(u-1).bit_length()
        for ell in range(max(1,h),h+first-1):
            near+=1;D=(limit((1<<ell)+u)-base)%mod
            # K/g>(A-1)/2 gives an integer upper limit independent of the residue.
            arch=((1<<(ell+1))+u-1)//u+1-ell
            if not D and arch>=b:pending.append([u,ell]);continue
            v=(D&-D).bit_length()-1 if D else b
            for s in range(2,min(arch,v-1)+1):
                A=s+ell;K=1<<A;g=u<<s
                if A>=4 and K>g>18 and K>256 and (A-1)*(g-2)<K+A:bits|=1<<s
        masks.append(bits);count+=bits.bit_count()
    assert not pending
    s=''.join(format(w,'x')+'\n' for w in masks)
    return dict(kernels=len(masks),nearShifts=near,pairs=count,empty=masks.count(0),largestExponent=max(x.bit_length()-1 for x in masks),maskSHA256=hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':print(json.dumps(replay()))
