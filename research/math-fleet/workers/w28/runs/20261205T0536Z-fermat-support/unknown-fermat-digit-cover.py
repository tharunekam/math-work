"""Upper bound cover of unknown Fermat prime supports for r >= 2^20."""
import sys
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
def rank_two_library():
    path=Path(__file__).with_name('unknown-fermat-rank-two-certificate.py')
    spec=spec_from_file_location('rank_two',path)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def merged_intervals(j, parity):
    L=2**j
    step=2**(32-j)
    top=2*L//step + 5
    sums=[0]
    for a in range(1,j+1):
        if a%2==parity:
            z=2**(j-a)
            sums+= [u+z for u in sums if u+z<=top]
    out=[]
    for u in sorted(sums):
        lo=max(L,step*(u-5)); hi=min(2*L-1,step*(u+5))
        if hi<lo:continue
        if out and lo<=out[-1][1]+1:out[-1]=(out[-1][0],max(out[-1][1],hi))
        else:out.append((lo,hi))
    return out

def main():
    rt=rank_two_library()
    # Every integer r in the cover is tested. Fermat witnesses of compositeness
    # remove cases; a composite passing the filter would simply face the same sieve.
    count=0;fine=0;bad=[]; tested=0
    js=list(map(int,sys.argv[1:])) or range(20,32)
    for j in js:
        block=[0,0,0,0]
        for parity in (0,1):
            residue=(1,5)[parity]  # 1 mod 3 => a even; 2 mod 3 => a odd
            for l,h in merged_intervals(j,parity):
                for r in range(l + (residue-l)%6, h+1,6):
                    block[0]+=1
                    if any(r%p==0 for p in (5,7,11,13,17,19,23,29,31,37)) or pow(2,r-1,r)!=1:continue
                    block[1]+=1
                    ok,_=rt.excludes(r,False)
                    if not ok:
                        block[2]+=1
                        ok,_=rt.excludes(r,True)
                        if not ok:bad.append(r);block[3]+=1
        print(j,*block,flush=True);count+=block[0];tested+=block[1];fine+=block[2]
    print('cover integers, screened bases, second passes, residual',count,tested,fine,bad,flush=True)
    assert not bad
    if not sys.argv[1:]:
        assert (count,tested,fine)==(491518,84193,1315)

if __name__=='__main__':
    main()
