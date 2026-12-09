"""Generate replayable certificates for the sharp uniform shift bound.

The sieve and the greedy cutoff only generate witnesses. Lean verifies each
marked integer, each eligible Fibonacci shift, and interval coverage separately.
"""
import argparse
import json
from math import isqrt
from pathlib import Path

CAP = 196_443
CEILING = 30_000_000
HUNDRED_MILLION_EXCEPTIONS = (51_286_929, 64_809_317, 74_299_169, 86_324_222, 94_478_604)
HERE = Path(__file__).resolve().parent

def prime_bytes(end):
    sieve = bytearray(b'\x01') * (end + 1)
    sieve[:3] = b'\0' * 3
    for p in range(2, isqrt(end) + 1):
        if p == 2 or sieve[p]:
            sieve[p*p::p] = bytes((end-p*p)//p + 1)
    packed = bytearray(end//8 + 1)
    for n in range(3, end+1, 2):
        if sieve[n]:
            packed[n//8] |= 1 << (n%8)
    return packed

def shift_rows():
    f = [0, 1]
    while f[-1] <= CAP:
        f.append(sum(f[-2:]))
    rows = {}
    for s in range(2,len(f)):
        for t in range(2,len(f)):
            u = f[s] + f[t]**2
            if u <= CAP and (f[s]%2 or f[t]%2):
                rows.setdefault(u, (u,s,t))
    return sorted(rows.values())

def translated(packed, start, end):
    assert start % 8 == 0
    return int.from_bytes(packed[start//8:end//8+1], 'little') & ((1 << (end-start+1))-1)

def write_rows(out, rows):
    entries = ',\n  '.join('(%d,%d,%d)' % r for r in rows)
    text = f"""import SegmentSieveCore
namespace A154258.SegmentedPrimeCover
def shifts : List (Nat × Nat × Nat) := [
  {entries}]
theorem shifts_valid : rowBudget {CAP} shifts = true := by decide +kernel
end A154258.SegmentedPrimeCover
"""
    (out/'BudgetShiftRows.lean').write_text(text)

def write_divisor_table(out, ceiling=CEILING):
    # Reproduce keepDivisor exactly. Above 79², its wheel includes composites.
    wheel = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
             37, 41, 43, 47, 53, 59, 61, 67, 71, 73)
    page_count = (isqrt(ceiling) + 1 + 127) // 128
    groups = []
    for start in range(0, page_count, 3):
        name = f"TrialGroup{start:02d}"
        groups.append(name)
        lines = ["import DivisorPages", "namespace A154258.SegmentedPrimeCover",
                 "set_option maxRecDepth 32768"]
        for page in range(start,min(start+3, page_count)):
            vals = [q for q in range(max(2,128*page),128*(page+1))
                    if all(q == d or q % d for d in wheel)]
            lines.append(f"def trial{page} : List Nat := {vals}")
            lines.append(f"theorem trial_eq{page} : divisorPage {page} = trial{page} := by decide +kernel")
        lines.append("end A154258.SegmentedPrimeCover")
        (out/(name+".lean")).write_text("\n".join(lines)+"\n")
    (out/"TrialDivisors.lean").write_text("".join(f"import {g}\n" for g in groups))

def write_checks(flags, origin, width, qs):
    count = (qs+127)//128
    checks = []
    for page in range(count):
        checks.append(f"private theorem check{page} : (divisorPage {page}).all (testPrime {flags} {origin} {width}) = true := by\n  rw [trial_eq{page}]\n  decide +kernel")
    names = ", ".join(f"check{i}" for i in range(count))
    indices = list(range(count))
    checks.append(f"theorem prime_bits : (divisorsBelow {qs}).all (testPrime {flags} {origin} {width}) = true := by\n  apply pages_sound\n  change (List.range {count}).all _ = true\n  rw [show List.range {count} = {indices} by decide +kernel]\n  simp only [List.all_cons, List.all_nil, {names}, Bool.true_and]")
    return "\n".join(checks)

def write_segment(out, packed, rows, start, end):
    origin = max(0,start-CAP)//8*8
    flags = translated(packed,origin,end)
    mask = ((1 << (end-start+1))-1) << (start-origin)
    left = mask
    for u,_,_ in rows:
        left &= ~(flags << u)
        if not left:
            break
    assert not left
    origin = (start-u)//8*8
    qs = isqrt(end)+1
    assert origin > qs
    flags = translated(packed,origin,end)
    lower, width = start-origin, end-origin
    tag = f'B{start}'
    source = f"""import BudgetShiftRows
import TrialDivisors
namespace A154258.SegmentedPrimeCover.{tag}
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def flags : Nat := 0x{flags:x}
{write_checks("flags",origin,width,qs)}
theorem coverage : coverTest flags {lower} {width} shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
end A154258.SegmentedPrimeCover.{tag}
"""
    (out/f'Segment{start}.lean').write_text(source)
    return dict(start=start,end=end,origin=origin,lower=lower,width=width,qs=qs,max_shift=u,prime_bits=flags.bit_count())

def segments(ceiling=CEILING):
    blocks = [(CAP+1, 4_004_000), (4_004_001, CEILING)]
    if ceiling > CEILING:
        blocks.append((CEILING + 1, ceiling))
    for a,b in blocks:
        for start in range(a,b+1,100_000):
            end = min(start+99_999,b)
            cursor = start
            for exceptional in HUNDRED_MILLION_EXCEPTIONS:
                if cursor <= exceptional <= end:
                    if cursor < exceptional:
                        yield (cursor, exceptional-1)
                    cursor = exceptional+1
            if cursor <= end:
                yield (cursor, end)

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--pilot', action='store_true')
    parser.add_argument('--output',type=Path,default=HERE/'generated')
    parser.add_argument('--through', type=int, choices=[CEILING, 40_000_000, 100_000_000], default=CEILING)
    args=parser.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    rows=shift_rows()
    assert len(rows)==277
    write_rows(args.output,rows)
    write_divisor_table(args.output, args.through)
    packed=prime_bytes(args.through)
    intervals=list(segments(args.through))
    if args.pilot:
        intervals=[(a,b) for a,b in intervals if a in (196444,4004001,17504001,29904001)]
    manifest=[write_segment(args.output,packed,rows,a,b) for a,b in intervals]
    (args.output/'segments.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(len(intervals),manifest[0],manifest[-1],flush=True)
