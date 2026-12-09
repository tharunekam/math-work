"""Recompute the order-eight character in the independent presentation i^2=-1 over F7."""
from collections import Counter
import json
from pathlib import Path
from check_tile_theory import slots,M,TRIPLE,SHORT4,LONG4,Q


def mul(x,y):
    a,b=x;c,d=y
    return ((a*c-b*d)%7,(a*d+b*c)%7)


def main():
    power=[(1,0)]
    alpha=(2,2)
    for k in range(8):power.append(mul(alpha,power[-1]))
    assert power[4]==(6,0) and power[8]==(1,0) and len(set(power[:8]))==8
    assert tuple((v+3*w+c)%7 for v,w,c in zip(power[2],alpha,(1,0)))==(0,0)
    def gain(o,i):
        return tuple((sum(power[b%8][k] for b in i)-sum(power[a%8][k] for a in o))%7 for k in (0,1))
    def alpha_coords(v):
        # x + y*i = a+b*(2+2*i)
        x,y=v
        return ((x-y)%7,4*y%7)
    def norm(v):return (v[0]**2+v[1]**2)%7
    shapes={"T":TRIPLE,"G":SHORT4,"H":LONG4}
    supported={};gains={}
    for tag,ds in shapes.items():
        row=[gain([-j*k for j in ds],[j*k for j in ds]) for k in range(8)]
        supported[tag]=[k for k,x in enumerate(row) if x!=(0,0)]
        gains[tag]=[alpha_coords(v) for v in row]
    assert supported=={"T":[2,3,5,6],"G":[2,6],"H":[2,6]}
    data=json.loads((Path(__file__).resolve().parent.parent/"triage-upper/tile-scale-certificate.json").read_bytes())
    assert all(list(map(list,row))==data["rows"][tag] for tag,row in gains.items())
    # For each j the difference alpha^j-alpha^-j is imaginary, hence
    # every possible sum at p is in alpha^p times the imaginary axis.
    lines=[]
    for p in range(4):
        line={mul(power[p],(0,k)) for k in range(7)}
        assert {norm(x) for x in line}=={0,1,2,4}
        assert all(line&nextline=={(0,0)} for nextline in lines)
        lines.append(line)
    quartet=[(22,25),(26,21),(28,19),(46,1)]
    basic=[(19,23),(24,18),(27,15)]
    tally=Counter();sample=[];counts={}
    for C in range(26,221):
        o,i=slots(C)
        P=[(C-a,C-b) for a,b in Q]
        assert gain([a for a,b in P],[b for a,b in P])==(0,0)
        if C%8 not in (2,6):continue
        oo={a for a,b in M if a>=0}|{a for a,b in quartet}|{10}
        ii={b for a,b in M if b>=0}|{b for a,b in quartet}
        if not oo<=o or not ii<=i:continue
        g=gain(o-oo,i-ii)
        assert norm(g)==6 and all(g not in line for line in lines)
        assert alpha_coords(g)==({2:(1,2),6:(5,2)}[C%8])
        assert gain([a for a,b in basic],[b for a,b in basic])==(0,0)
        tally[C%8]+=1
        if C in (70,90,150):
            sample.append((C,alpha_coords(g),norm(g)))
            q1=sum(b-a for a,b in quartet);q2=sum(b*b-a*a for a,b in quartet)
            d1=56-C;d2=-C*C+26*C+1124
            assert (q1-d1)%2==0 and (q2-d2)%4==0
            odd_t=(q1-d1)//2%2;odd_p_odd_t=(q2-d2)//4%2
            even_t=((C-22)-odd_t)%2
            assert odd_t==odd_p_odd_t==even_t==1
            counts[C]=[odd_t,odd_p_odd_t,even_t]
    assert len(sample)==3
    print(json.dumps({"status":"pass","field":"i^2=-1 over F7; alpha=2+2i",
                     "allowed_nonzero_gain_scales_mod8":supported,
                     "raw_character_targets_in_1_alpha_basis":sample,"checked_widths_by_mod8":tally,
                     "square_lines":4,"zero_gain_Q_padding_layers":195,
                     "odd_T_odd_center_T_even_T_parities":counts,
                     "entire_cap_checked":False},sort_keys=True))


if __name__=="__main__":main()
