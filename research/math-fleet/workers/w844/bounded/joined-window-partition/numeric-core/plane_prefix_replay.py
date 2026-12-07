"""Compare disjoint event intervals and bit-plane prefix sums on original E4 operands."""
from pathlib import Path
from time import perf_counter_ns
import hashlib
import json

root = Path(__file__).resolve().parent
source = (root / "row_numbers.py").read_text()
env = {"__file__": str(root / "row_numbers.py")}
exec(source[:source.index("rows=[]")], env)
masks, pattern, count = env["nums"], env["pattern"], env["count"]
x, y = 30110134441897, 31110

def counters(stops):
    planes = []
    for stop in stops:
        carry = (1 << stop)-1
        index = 0
        while carry and index < len(planes):
            old = planes[index]
            planes[index] = carry ^ old
            carry &= old
            index += 1
        if carry:
            planes.append(carry)
    return planes

def plane_total(mask, stops):
    return sum((mask & plane).bit_count() << i for i, plane in enumerate(counters(stops)))

def events_total(mask, stops):
    return sum(count(mask, 0, stop) for stop in stops)

def ordered_events(mask, width, whole, pos, neg):
    event = sorted([(t, 1) for t in pos]+[(t, -1) for t in neg])+[(width, whole)]
    active, previously, answer, inspected, calls = sum(d for t,d in event), 0, 0, 0, 0
    for finish, change in event:
        assert previously <= finish <= width
        if active and finish != previously:
            answer += active*count(mask, previously, finish)
            inspected += finish-previously
            calls += 1
        previously, active = finish, active-change
    return answer, inspected, calls

def row_detail(A, S):
    rough = masks["RLm"]
    whole_mask = (1 << S)-1
    mask = whole_mask
    rows = []
    for p in masks["MLm"]:
        w = x//p
        if w//(2*A+1) <= p:
            break
        rough &= ~pattern(p, ((y+1)//p).bit_length())
        if p >= 17:
            a,b = y//p+1,y+1
            u=max(a,min(b,w//(2*(A+S)+1)+1))
            v=max(a,min(b,w//(2*A+1)+1))
            sign_count, stops = [], []
            for key in ("PLm","NLm"):
                surviving = masks[key]&rough
                sign_count.append(count(surviving,a,u))
                local = (surviving>>u)&((1<<(v-u))-1)
                points = []
                while local:
                    bit = local&-local
                    j = u + bit.bit_length()-1
                    points.append((w//j+1)//2-A)
                    local ^= bit
                assert all(0<=q<=S for q in points)
                stops.append(points)
            plus, minus = stops
            whole=sign_count[0]-sign_count[1]
            raw=whole*mask.bit_count()+events_total(mask,plus)-events_total(mask,minus)
            t0=perf_counter_ns()
            baseline, inspected, calls=ordered_events(mask,S,whole,plus,minus)
            t1=perf_counter_ns()
            planes=whole*mask.bit_count()+plane_total(mask,plus)-plane_total(mask,minus)
            t2=perf_counter_ns()
            assert baseline==planes==raw,(S,A,p)
            rows.append({"p":p,"partial_operands":len(plus)+len(minus),"joined_calls":calls,
                         "joined_input_bits":inspected,"plane_calls":bool(whole)+len(counters(plus))+len(counters(minus)),
                         "joined_ns":t1-t0,"plane_ns":t2-t1,"contribution":str(raw)})
        mask &=~(pattern(p,((S+p)//p).bit_length())>>((A+(p+1)//2)%p))&whole_mask
    return rows

sample = json.loads((root/"ScalarFull.json").read_text())["rows"]
selected={0,65536,983040,1015808,1638400,4456448}
results=[]
for frame in sample:
    if frame["A"] not in selected:
        continue
    rows=row_detail(frame["A"],frame["S"])
    assert sum(int(r["contribution"]) for r in rows)==frame["sum"]
    results.append({"start":frame["A"],"width":frame["S"],"sum":frame["sum"],"prime_rows":rows})
def total(stat): return sum(row[stat] for fr in results for row in fr["prime_rows"])
report={"input_sha256":hashlib.sha256((root/"ScalarFull.json").read_bytes()).hexdigest(),
        "method":"Exact original disjoint signed events and bit-plane ripple carries independently recover each binary-mask component. Elapsed times refer only to Python integers.",
        "segments":len(results),"prime_rows":sum(len(fr["prime_rows"]) for fr in results),
        "partial_operands":total("partial_operands"),"joined_calls":total("joined_calls"),
        "plane_calls":total("plane_calls"),"joined_ns":total("joined_ns"),"plane_ns":total("plane_ns"),
        "frames":results}
(root/"plane-prefix-replay.json").write_text(json.dumps(report,separators=(",",":"))+"\n")
print({k:v for k,v in report.items() if k!="frames"},flush=True)

