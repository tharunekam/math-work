"""Replay each closed arithmetic witness appearing in the cutoff theorems."""
from hashlib import sha256
from pathlib import Path
import json
import re

def main():
    here=Path(__file__).resolve().parent
    file=here/"Rule30WesternCutoffs.lean"
    if not file.is_file():
        file=here.parent/"w51-rule30-20261205t0202z"/"lean"/file.name
    src=file.read_text()
    certificates=[tuple(map(int,m)) for m in re.findall(r"certified (\d+) (\d+) (\d+) \(by decide\)",src)]
    thresholds=[tuple(map(int,m)) for m in re.findall(r"starts (\d+) (\d+) (\d+) (\d+) \(by decide\)",src)]
    assert certificates==[(1,3,2),(2,8,2),(4,29,31),(8,400,501)]
    assert thresholds==[(2,4,28,20),(104,8,399,367)]
    # Fixed physical coordinate x is bit x+origin. These rows use no translated edge update.
    origin=521
    row=1<<origin
    rows=[]
    for t in range(518):
        rows.append(row); row=(row<<1)^(row|(row>>1))
    def at(t,x):
        return (rows[t]>>(origin+x))&1
    cycles=[]
    for p,r,t in certificates:
        def word(u):
            return sum(at(u,j-u)<<j for j in range(r+1))
        a,b,c=map(word,(t,t+p,t+2*p))
        assert a^b==1<<r and a==c
        cycles.append({"spacing":p,"depth":r,"reference_time":t,"flipped_bit":r,"exact_2p_window_return":True})
    starts=[]
    for d,p,r,witness in thresholds:
        def first(i):
            return next((j for j in range(r+1) if at(i+j,-i)!=at(i+p+j,-(i+p))),None)
        assert first(d)==witness and first(d+1) is None
        agree=first(d+1)
        assert agree is None
        first_actual=next(j for j in range(r+2) if at(d+1+j,-(d+1))!=at(d+1+p+j,-(d+1+p)))
        assert first_actual==r+1
        starts.append({"spacing":p,"last_smaller_distance":d,"last_smaller_first_age":witness,
            "first_full_plateau_distance":d+1,"first_full_plateau_disagreement_age":first_actual})
    # Exhaust all pairs in a physical sample containing the transient and many full cycles.
    sample=520
    width=399
    centre=sample+width+2
    bits=1<<centre
    records=[0]*(sample+1)
    for t in range(sample+width+1):
        for d in range(max(0,t-width),min(t,sample)+1):
            records[d]|=((bits>>(centre-d))&1)<<(t-d)
        bits=(bits<<1)^(bits|(bits>>1))
    full=[]
    for R,D,P,ages in [(28,3,4,[3,8]),(399,105,8,[3,8,29])]:
        mask=(1<<(R+1))-1
        ws=[w&mask for w in records]
        for d in range(sample+1):
            for e in range(d,sample+1):
                assert (ws[d]==ws[e])==(d==e or min(d,e)>=D and d%P==e%P)
        codes=[sum(((ws[d]>>a)&1)<<j for j,a in enumerate(ages)) for d in range(D,D+P)]
        assert len(set(codes))==P and len(set(ws))==D+P
        full.append({"last_age":R,"unique_initial_records":D,"cycle":P,"distinct_records":len(set(ws)),
                     "sampled_pairs":(sample+1)*(sample+2)//2,"phase_samples":ages,"sample_codes":codes})
    return {"all_pair_classifications":full,"source_sha256":sha256(file.read_bytes()).hexdigest(),"physical_origin_bit":origin,
            "physical_rows":len(rows),"kernel_certificate_rows":cycles,"first_plateaux":starts,"kernel_checked":False}
if __name__=="__main__":
    print(json.dumps(main(),indent=2))
