"""Verify all 4,253 fixed 12-odd fibers at the threshold of 24 total points."""
from collections import Counter
import hashlib
import json
from dense_catalogue import high_masks
from high_side import certify


def part(mask, parity):
    return sum(1<<j for j in range(23-parity) if mask >> (2*j+parity) & 1)


def run():
    exceptions = [31804531573431,32608170874599]
    witnesses = {part(m,1):part(m,0) for m in exceptions}
    assert len(witnesses)==2 and all(m.bit_count()==12 and v.bit_count()==12 for m,v in witnesses.items())
    results = []
    for odd in high_masks(22,12):
        if odd not in witnesses:
            _,stat=certify(odd,1,total=23)
            results.append((odd,[stat]))
            continue
        word=witnesses[odd]
        selected=excluded=0
        cases=[]
        for i in range(23):
            bit=1<<i
            opposite_yes = 0 if word & bit else bit
            opposite_no = bit if word & bit else 0
            _,stat=certify(odd,1,total=23,selected=selected|opposite_yes,excluded=excluded|opposite_no)
            cases.append(stat)
            selected |= bit if word & bit else 0
            excluded |= 0 if word & bit else bit
        assert selected==word and selected|excluded==(1<<23)-1
        results.append((odd,cases))
    assert len(results)==4253 and len(set(odd for odd,_ in results))==len(results)
    sums=Counter()
    for odd, rows in results:
        for r in rows:
            sums.update({k:v for k,v in r.items() if k in ("nodes","conflict","packings","progressions")})
    return {"fixed_odd_points":12,"families":len(results),"listed_exceptions":exceptions,
        "exceptional_odd_even":witnesses,"mismatch_cases_per_exception":23,
        "threshold_for_all_unlisted_combinations":23,"packing_counts":dict(sums),
        "statistics_sha256":hashlib.sha256(json.dumps(results,separators=(",",":")).encode()).hexdigest()}


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
