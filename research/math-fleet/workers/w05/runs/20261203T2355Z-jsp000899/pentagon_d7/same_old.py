"""Two distinct spectra with the same old hit c must differ by a fresh α↔β swap.
The four moment identity fixes both radii. Check that the physical seed-center
intersection spectra cannot actually realize this replacement.
"""
import json
from mpmath import iv
from generic_zero import ivr,ki,A,old,r5,seed,sqdist

def disjoint(a,b):return a.b<b.a or b.b<a.a

def supports(a,b):
    near=sorted([[j for j,w in enumerate(b) if not disjoint(v,w)] for v in a],key=len)
    def m(i,u):return i==len(near) or any(not(u>>j)&1 and m(i+1,u|1<<j) for j in near[i])
    return m(0,0)

def run():
    mu=ivr(27)/10;vv=iv.sqrt(5)/2;lo,hi=mu-vv,mu+vv;rows=[];unresolved=[]
    for j,c in enumerate(old):
        spectra=[]
        for sign in (-1,1):
            R=ivr(7)/10+sign*iv.sqrt(5)/10;x=(1+R-c)/2;sq=R-x*x
            if sq.b<0:break
            assert sq.a>0;y=iv.sqrt(sq);spectra.append([sqdist((x,y),s) for s in seed])
        if len(spectra)!=2:rows.append({'old_index':j,'one_radius_nonphysical':True});continue
        p,q=spectra;ok=supports(p+[hi],q+[lo]);rows.append({'old_index':j,'spectra_with_swapped_entries_equal':ok})
        if ok:unresolved.append(j)
    return {'decimal_precision':iv.dps,'cases':rows,'unresolved':unresolved}
if __name__=='__main__':print(json.dumps(run(),indent=2))
