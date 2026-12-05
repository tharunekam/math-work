"""Check each forced translation period using positive shared points and previously checked nonincidences."""
from array import array
from base64 import b64decode
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import argparse,sys,zlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;sp=spec_from_file_location('geometry',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
N=2187
def geometry():
    D=g.relations.geometry(g.load(H/'direct-census.json')['sample_record'])
    ns=set(g.load(H/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484}
    masks=[zlib.decompress(b64decode(g.load(H/(s+'-forbidden-sums.json'))['bitmask_zlib_base64'])) for s in ('nonvector','bose','pencil','symmetric','implication')]
    extra={(min(u,g.neg[u]),f['possible_line_sum']) for f in g.load(H/'bare-unconditional-merged-planes.json')['facts'] for u in f['required_signed_differences']}
    def nonlinear(triple):
        t=g.add(triple[0],g.add(triple[1],triple[2]))
        for a,b in combinations(triple,2):
            d=min(g.sub(a,b),g.sub(b,a));k=d*N+t
            if (d in D and D[d]!=t)or(d in ns and t==0)or((d,t) in extra)or any(m[k//8]&(1<<(k%8)) for m in masks):return True
        return False
    return D,ns,nonlinear
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('groups','initial','steps','expected'):p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args();r=a.groups.read_bytes();g.check(sha256(r).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93','Unverified canonical groups')
    K=array('I');K.frombytes(r)
    if sys.byteorder!='little':K.byteswap()
    state=bytearray(a.initial.read_bytes());g.check(sha256(state).hexdigest()=='50999c336d424dc37372b66823afdc6de6ba0629f3113ae253bfb360f1e2b00c','Unverified initial cells')
    D,ns,nonlinear=geometry();lines=a.steps.read_text().splitlines()
    for line in lines:
        field=line.split();c,f=int(field[0]),int(field[1]);cause=field[2];bad,n=map(int,field[3:5]);coords=iter(map(int,field[5:]))
        g.check(f!=2 and state[c]==0,'Wrong or previously known hypothesis')
        fixed={x for x in range(N) if state[K[f*N+x]]==1};g.check(g.rank_lower_bound(sorted(fixed)),'Rank not above 3')
        assumed=fixed|{x for x in range(N) if K[f*N+x]==c};periods=[]
        for _ in range(n):
            d,k=next(coords),next(coords);T=[next(coords) for _ in range(k)]
            g.check(d==min(d,g.neg[d]) and d!=0 and len(T)==len(set(T)) and k in (3,4),'Bad shared triple or quadruple')
            g.check(all(x in assumed and g.sub(x,d) in assumed for x in T) and (k==4 or nonlinear(T)),'No certified equality with translated plane')
            periods.append(d);assumed.update(g.add(x,v) for x in list(assumed) for v in (d,g.neg[d]))
        g.check(next(coords,None) is None,'Malformed period trace')
        if cause=='N':g.check(any(d in ns for d in periods),'No nonshort period')
        elif cause=='I':g.check(len(set(periods))>=2,'Periods dependent')
        elif cause=='O':g.check(len(assumed)>=28,'No overfull plane')
        elif cause=='E':g.check(bad in assumed and state[K[f*N+bad]]==2,'Absent previously excluded point')
        else:raise ValueError('Unknown proof type')
        state[c]=2
    out=bytes(state[v] for v in K);g.check(out==a.expected.read_bytes(),'Wrong incidence result')
    print('Verified',len(lines),'stabilizer exclusions with',out.count(2),'outside cells.',sha256(out).hexdigest())
if __name__=='__main__':main()
