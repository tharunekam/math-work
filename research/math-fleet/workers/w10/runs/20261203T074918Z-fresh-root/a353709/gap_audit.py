"""Report bounded occurrence gaps of low bits and their overlap with fresh singleton terms."""
import bisect
from collections import Counter
import json
from pathlib import Path
from sequence import reference, sequence


def audit(n=20000):
    values = sequence(n)
    assert values[:768] == reference(min(768,n))
    fresh = [(i,x) for i,x in enumerate(values) if x and x & (x-1) == 0]
    observed = {}
    for b in range(12):
        ps = [i for i,x in enumerate(values) if x & (1 << b)]
        gaps = [(s,t) for s,t in zip(ps,ps[1:]) if t-s >= 5]
        inside = []
        for idx, val in fresh:
            if val <= 1 << b: continue
            j = bisect.bisect_left(ps,idx)
            if 0 < j < len(ps):
                left, right = ps[j-1:j+1]
                if left < idx < right and right-left>=5:
                    inside.append({'index':idx,'singleton':val,'gap':[left,right]})
        observed[b] = {'occurrences':len(ps),'completed_gap_histogram':dict(sorted(Counter(t-s for s,t in zip(ps,ps[1:])).items())), 'wide_gap_count':len(gaps),'last_wide_gap':gaps[-1:], 'fresh_singletons_strictly_inside_wide_gaps':inside,'wide_gaps_first_10000':sum(t<10000 for s,t in gaps)}
    dyadic_clear={}
    for k in range(1,12):
        mask=(1<<k)-1
        times=[i for i in range(n-1) if not mask & (values[i]|values[i+1])]
        dyadic_clear[k]={'count':len(times),'last_first_index':times[-1:]}
    hits={x:i for i,x in enumerate(values)}
    mex=next(x for x in range(n+1) if x not in hits)
    complete={k:max(hits[x] for x in range(1<<k)) for k in range(1,mex.bit_length()+1) if 1<<k<=mex}
    return {'length':n,'first_terms':values[:32],'max_term':max(values),'mex_after_prefix':mex,'fresh_powers':fresh,'completion_index_of_interval_0_through_2^k_minus_1':complete,'bits':observed,'adjacent_dyadic_clear':dyadic_clear}


if __name__ == '__main__':
    out=Path(__file__).with_name('gap-audit.json')
    out.write_text(json.dumps(audit(),indent=2)+'\n')
