"""Count central spatial triples on the single-seed orbit and check their temporal balance at each prefix."""
from pathlib import Path
import hashlib,json,sys
horizon=int(sys.argv[1])
row=1;hist=[0]*8;black=0;worst=0;first_peak=0;dyadic=[];scalar={0};bits=bytearray((horizon+7)//8)
for t in range(horizon):
    # Bit positions increase to the right; pattern index is the binary spelling LCR.
    three=(row>>(t-1))&7 if t else (row&3)<<1
    left=three&1;middle=(three>>1)&1;right=(three>>2)&1
    code=left*4+middle*2+right;hist[code]+=1;black+=middle
    bits[t//8]|=middle<<(t%8)
    if t<192:
        assert [left,middle,right]==[int(i in scalar) for i in [-1,0,1]]
        scalar={i for i in range(-t-1,t+2) if ((i-1 in scalar) != (i in scalar or i+1 in scalar))}
    row=(row<<2)^((row<<1)|row)
    end=(row>>(t+1))&1; n=t+1
    motif=hist[2]+hist[3]-hist[0]-hist[5]
    signed=2*black-n
    assert motif==signed+end-1
    if abs(signed)>worst:worst=abs(signed);first_peak=n
    if n&(n-1)==0:dyadic.append(dict(N=n,patterns={format(i,'03b'):v for i,v in enumerate(hist)},black=black,endpoint=end,signed=signed,motif=motif))
result=dict(horizon=horizon,single_seed=True,pattern_order='L,C,R',total_identity_checks=horizon,scalar_reference_steps=192,packed_center_bits_sha256=hashlib.sha256(bits).hexdigest(),max_abs_prefix_discrepancy=worst,first_time_of_max=first_peak,dyadic=dyadic)
Path('/dev/shm/w383-pack/motif-scan.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dyadic[-1]))
