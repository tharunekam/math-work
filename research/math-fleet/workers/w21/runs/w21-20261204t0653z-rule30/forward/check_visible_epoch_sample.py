"""Finite sample for the conditional eastern-complexity criterion; no later true center is read."""
from hashlib import sha256
import json

def actual_row_upto(onset):
    black={0}
    for a in range(onset):
        black={i for i in range(-a-1,a+2) if
               (i-1 in black)^((i in black) or (i+1 in black))}
    return black

def word(east, center_word, epochs):
    packed=sum(1<<(i-1) for i in east if i>0)
    positive={i for i in east if i>0}
    values=[]
    for _ in range(epochs):
        out=[]
        for b in center_word:
            assert (1 in positive)==bool(packed&1)
            if not b:out.append(str(packed&1))
            ext=positive|({0} if b else set()); right=max(ext or {0})+1
            positive={i for i in range(1,right+1) if (i-1 in ext)^((i in ext) or (i+1 in ext))}
            packed=((packed<<1)|b)^(packed|(packed>>1))
        values.append(''.join(out))
    return values

def sample():
    N,p,n=7,2,64
    x=actual_row_upto(N);w=(n-1)*p+1;d=6*w//59;size=w+d+1;L=w+8*d
    phase=int(0 in x);center_word=(phase,1-phase);starts=(L-N)//p+1
    V=word(x,center_word,starts+n-1)
    factors={tuple(V[r:r+n]) for r in range(starts)}
    assert (w,d,size,L,starts,len(factors))==(127,12,140,223,109,35)
    assert N+p*len(factors)<size
    return dict(onset=N,period=p,phase_word=center_word,initial_positive_sites=sorted(i for i in x if i>0),
                factor_length=n,number_of_tested_epoch_starts=starts,observed_distinct_factors=len(factors),
                gate_word_sha256=sha256(''.join(V).encode()).hexdigest(),kit_snapshot_width=w,
                guaranteed_distinct_singleton_snapshots=size,latest_sample_age=L,
                most_snapshots_explainable=N+p*len(factors),latest_center_age_needed=L+w,
                actual_center_not_read_after=N,center_root_proved=False)
if __name__=='__main__':print(json.dumps(sample(),indent=2))
