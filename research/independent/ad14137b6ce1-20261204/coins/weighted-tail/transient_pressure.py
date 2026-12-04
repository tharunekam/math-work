"""Improve the existing Collatz pressure prefactor after a finite transient.

All matrix weights, propagation, normalization, and final ratios are upper
bounds obtained using integers. This leaves the growth rate unchanged.
The certificate for depth N applies only to word widths at least N.
"""
from fractions import Fraction as F
from pathlib import Path
import sys, json, hashlib
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'joins'))
from check_dual_pressure import SCALE, TILT, TARGET, candidate, partition, upper_power


def max_ratio(xs,vs):
    j=0
    for i in range(1,len(xs)):
        if xs[i]*vs[j]>xs[j]*vs[i]:j=i
    return F(xs[j],vs[j])


def powtwo(e):return F(1<<e) if e>=0 else F(1,1<<(-e))


def main():
    requested=(32,64,128,256,512,1024)
    intervals=[];partition(F(0),F(1,2),intervals)
    totals={n:F(0) for n in requested};details={n:[] for n in requested}
    for lo,hi in intervals:
        theta=(lo+hi)/2;p,d=theta.as_integer_ratio()
        v,g,to0,to1=candidate(theta)
        charge=[upper_power(F(TILT*i,d)) for i in g]
        higgs=upper_power(TILT*(hi-lo)/2)
        # Recheck the same matrix supervector, not merely its numerical fit.
        for i in range(d+1):
            assert higgs*(SCALE*v[to0[i]]+charge[i]*v[to1[i]])*TARGET.denominator <= TARGET.numerator*SCALE**2*v[i]
        vectors=[[SCALE]*(d+1),[upper_power(F(TILT*i,d)) for i in range(d+1)]]
        exponents=[-30,-30]
        for n in range(1,max(requested)+1):
            for which in (0,1):
                old=vectors[which]
                new=[higgs*(SCALE*old[to0[i]]+charge[i]*old[to1[i]]) for i in range(d+1)]
                shift=max(0,max(new).bit_length()-53)
                if shift:new=[(x+(1<<shift)-1)>>shift for x in new]
                vectors[which]=new;exponents[which]+=shift-60
            if n in totals:
                direct=max_ratio(vectors[0],v)*v[-1]*powtwo(exponents[0])/TARGET**n
                reflected=max_ratio(vectors[1],v)*v[0]*powtwo(exponents[1])/TARGET**n
                contribution=F(higgs,SCALE)*(direct+reflected)
                totals[n]+=contribution
                details[n].append({'interval':[str(lo),str(hi)],'contribution':str(contribution),
                                   'mantissa_exponents':exponents.copy()})
        print('interval',str(lo),str(hi),'finished',flush=True)
    report={'scope':'finite transient improvement to the fixed 14-interval pressure certificate',
            'root_solved':False,'growth_rate':str(TARGET),'tilt':TILT,
            'rows':[{'minimum_width':n,'prefactor':str(totals[n]),
                     'prefactor_decimal':float(totals[n]),'intervals':details[n]} for n in requested],
            'input_sha256':{str(p.relative_to(Path(__file__).resolve().parents[1])):hashlib.sha256(p.read_bytes()).hexdigest()
             for p in [Path(__file__),Path(__file__).resolve().parents[1]/'joins/check_dual_pressure.py']}}
    Path(__file__).with_name('transient-pressure-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    for n in requested:print(n,float(totals[n]))


if __name__=='__main__':main()
