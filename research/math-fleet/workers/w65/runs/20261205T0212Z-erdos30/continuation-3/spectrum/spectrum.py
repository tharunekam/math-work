"""Measure the rich-shift spectrum and count unwrapped short progressions exactly."""
import argparse
import json
from math import ceil, gcd
from pathlib import Path

import numpy as np
from scipy.fft import irfft, rfft

POLYNOMIAL = {8: 0x43, 32: 0x409, 128: 0x402b, 512: 0x40027, 2048: 0x400003}

def rich_shifts(q):
    V=q*q-1
    powers=np.empty(V,dtype=np.uint32)
    state=1
    for i in range(V):
        powers[i]=state
        state <<= 1
        if state > V:
            state ^= POLYNOMIAL[q]
    assert state == 1 and np.unique(powers).size == V
    marks=np.flatnonzero((powers ^ powers[(np.arange(V,dtype=np.int64)*q)%V]) == 1)
    assert len(marks)==q
    counts=np.zeros(V,dtype=np.uint8)
    for x in marks:
        counts[(marks-5*x)%V]+=1
    assert counts.max()==3
    rich=counts==3
    assert rich.sum()==(q-2)**2//6 and not rich[::q+1].any()
    return rich

def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder='little').tobytes(),'little')

def bit_counts(rich,L,q):
    V=len(rich);word=pack(rich);mask=(1<<V)-1
    levels=[[] for _ in range(L.bit_length()+2)]
    for r in range(1,L+1):
        if not r%(q+1):
            continue
        left=((word<<r)&mask)|(word>>(V-r))
        right=(word>>r)|((word<<(V-r))&mask)
        item=left&right
        k=0
        while len(levels[k])==2:
            x,y=levels[k]; z=x^y
            levels[k]=[z^item]
            item=(x&y)|(z&item)
            k+=1
        levels[k].append(item)
    answer=np.zeros(V,dtype=np.uint16)
    carry=0
    for k,parts in enumerate(levels):
        a,b=(parts+[0,0])[:2]
        z=a^b
        digit=z^carry
        carry=(a&b)|(z&carry)
        arr=np.frombuffer(digit.to_bytes((V+7)//8,'little'),dtype=np.uint8)
        answer+=np.unpackbits(arr,bitorder='little',count=V).astype(np.uint16)<<k
    assert carry==0
    return answer

def summary(a):
    a=np.asarray(a)
    return {'min':int(a.min()),'max':int(a.max()),'mean':float(a.mean()),'zero':int((a==0).sum())}

def sample_summary(rich,q):
    V=len(rich);R=int(rich.sum()); f=rfft(rich.astype(np.float64))
    magnitudes=np.abs(f)
    ks=np.arange(1,len(f),dtype=np.int64)
    classes={
        'order_divides_q_plus_1':ks[ks%(q-1)==0],
        'order_divides_q_minus_1':ks[ks%(q+1)==0],
        'all_other_nonzero':ks[(ks%(q+1)!=0)&(ks%(q-1)!=0)]}
    stats={}
    for label,g in classes.items():
        best=g[np.argmax(magnitudes[g])]
        stats[label]={'max_abs':float(magnitudes[best]),'rms':float(np.sqrt(np.mean(magnitudes[g]**2))),
                      'max_over_q':float(magnitudes[best]/q),'one_peak_frequency':int(best),
                      'order_of_peak':V//gcd(int(best),V),'frequencies_with_conjugates':2*len(g)}
    # All-residue sum and difference correlations; rounding is checked against exact counts.
    Cdiff=irfft(f*f.conjugate(),n=V); Csum=irfft(f*f,n=V)
    max_roundoff=max(float(np.max(np.abs(C-np.rint(C)))) for C in (Cdiff,Csum))
    Cdiff=np.rint(Cdiff).astype(np.int32);Csum=np.rint(Csum).astype(np.int32)
    assert Cdiff[0]==R and Cdiff.sum()==R**2 and Csum.sum()==R**2 and max_roundoff<1e-5
    L=ceil(V/576)
    charges=bit_counts(rich,L,q)
    direct_ids=np.arange(V) if q<=32 else np.unique(np.r_[0,1,q-1,q+1,np.argmin(charges),
                                                            np.argmax(charges),np.linspace(0,V-1,41,dtype=int)])
    r=np.arange(1,L+1,dtype=int);r=r[r%(q+1)!=0]
    for a in direct_ids:
        assert charges[a]==int(np.count_nonzero(rich[(a-r)%V]&rich[(a+r)%V]))
        assert Csum[a]==np.count_nonzero(rich&np.roll(rich[::-1],int(a)+1)) if q<=128 else True
    # Sliding interval discrepancy at all locations at the scale used for the charge proof.
    pref=np.r_[0,np.cumsum(np.r_[rich,rich[:L-1]],dtype=np.int64)]
    intervals=pref[L:]-pref[:-L]; assert len(intervals)==V
    # Exact class fiber sizes diagnose real-space concentration behind any spectral peak.
    fibers={str(m):summary(np.bincount(np.flatnonzero(rich)%m,minlength=m)) for m in (q-1,q+1)}
    return {'q':q,'V':V,'primitive_polynomial':hex(POLYNOMIAL[q]),'rich_size':R,
            'fft_classes':stats,'difference_correlation_nonzero':summary(Cdiff[1:]),
            'sum_correlation_all':summary(Csum),'fft_correlation_max_roundoff':max_roundoff,
            'class_fibers':fibers,'L':L,'interval_population':summary(intervals),
            'all_phase_short_charge':summary(charges),'least_charge_phase':int(np.argmin(charges)),
            'charge_at_zero':int(charges[0]),'charges_by_phase_class':{
                'in_base_field':summary(charges[::q+1]),
                'in_norm_one':summary(charges[::q-1])},
            'asymptotic_endpoint_baseline':4*V/576**2}

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('orders',nargs='*',type=int,default=sorted(POLYNOMIAL));a.add_argument('--out',type=Path)
    args=a.parse_args();records=[]
    for q in args.orders:
        record=sample_summary(rich_shifts(q),q);records.append(record)
        if args.out:args.out.write_text(json.dumps(records,indent=2)+'\n')
        print(q,[(k,round(s['max_over_q'],3)) for k,s in record['fft_classes'].items()],record['all_phase_short_charge'],flush=True)
