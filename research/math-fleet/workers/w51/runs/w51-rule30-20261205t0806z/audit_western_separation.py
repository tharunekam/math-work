"""Test aligned western observations using fixed, signed spacetime coordinates."""
from hashlib import sha256
from pathlib import Path
import json

def first_bit(n):
    return (n & -n).bit_length()-1

def edge_certificate(p, target):
    mask=(1<<(target+1))-1
    word=1
    seen={}
    words=[]
    while word not in seen:
        seen[word]=len(words)
        words.append(word)
        word=((word<<2)^((word<<1)|word))&mask
    t=seen[word]
    period=len(words)-t
    firsts=[first_bit(words[t+i]^words[t+(i+p)%period]) for i in range(period)]
    assert set(firsts)=={target}
    assert period==2*p
    return {"spacing":p,"first_escaping_diagonal":target,"onset":t,"period":period}

def main():
    west_limit=1024
    max_spacing=32
    max_age=420
    last_site=west_limit+max_spacing
    last_time=last_site+max_age
    zero=last_time+3
    origin=1<<zero
    state=origin
    traces=[0]*(last_site+1)
    for t in range(last_time+1):
        for d in range(max(0,t-max_age),min(last_site,t)+1):
            traces[d]|=((state>>(zero-d))&1)<<(t-d)
        state=(state<<1)^(state|(state>>1))
    # Pointwise set evolution from the seed checks the orientation of the word.
    physical={0}
    comparisons=0
    for t in range(161):
        for d in range(t+1):
            assert ((traces[d]>>(t-d))&1)==(-d in physical)
            comparisons+=1
        physical={x for x in range(-t-1,t+2) if ((x-1 in physical)^((x in physical) or (x+1 in physical)))}
    certs=[edge_certificate(p,r) for p,r in [(1,3),(2,8),(4,29),(8,400)]]
    by_p={c["spacing"]:c for c in certs}
    pstats={}
    odd_factor_pairs=0
    for p in range(1,max_spacing+1):
        ages=[]
        for d in range(west_limit+1):
            bits=traces[d]^traces[d+p]
            least=bits & -bits
            power=p & -p
            power_diff=traces[d]^traces[d+power]
            assert least==(power_diff & -power_diff)
            odd_factor_pairs+=1
            ages.append(first_bit(bits) if bits else max_age+1)
        assert all(a<=b for a,b in zip(ages,ages[1:])),p
        power=p&-p
        if power in by_p:
            exact=by_p[power]["first_escaping_diagonal"]
            onset=by_p[power]["onset"]
            assert set(ages[onset:])=={exact},(p,onset,exact,set(ages[onset:]))
        first_max=ages.index(ages[-1])
        pstats[str(p)]={"last_observed_first_difference":ages[-1] if ages[-1]<=max_age else None,
                        "first_distance_attaining_last_observed_value":first_max}
    path=Path(__file__).with_name("Rule30WesternSeparation.lean")
    if not path.exists():
        path=Path(__file__).resolve().parent.parent/"w51-rule30-20261205t0202z"/"lean"/path.name
    odd=path.with_name("Rule30WesternOddScales.lean")
    return {"source_sha256":sha256(path.read_bytes()).hexdigest(),
            "western_odd_scales_sha256":sha256(odd.read_bytes()).hexdigest(),
            "odd_factor_pairs":odd_factor_pairs,
            "fixed_coordinate_observations":(last_site+1)*(max_age+1),
            "pointwise_spacetime_comparisons":comparisons,
            "physical_observer_pairs":(west_limit+1)*max_spacing,
            "spacings_checked":max_spacing,"largest_start":west_limit,"largest_age":max_age,
            "exact_finite_edge_orbits":certs,"observed_prefixes":pstats,"kernel_checked":False}

if __name__=="__main__":
    print(json.dumps(main(),indent=2))
