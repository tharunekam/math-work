"""Read the canonical pair stream, reclassify every pair, and verify every optimal family."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import struct
import sys

root = Path(sys.argv[1])
mask45 = (1 << 45) - 1
mask29 = (1 << 29) - 1
count = 2892294
trace = root / "opposed-21-20.uint64le"
assert trace.stat().st_size == 16 * count
reverse15 = [int(f"{i:015b}"[::-1], 2) for i in range(1<<15)]

def reflect(w):
    return (reverse15[w & 32767] << 30) | (reverse15[(w>>15)&32767] << 15) | reverse15[w>>30]

def read_tsv(filename):
    with (root/filename).open() as stream:
        for line in stream:
            yield tuple(map(int,line.split()))

def explicit(left, inward):
    right=reflect(inward)
    occupied = [bool((left if j<45 else right) & (1 << (j if j<45 else j-45))) for j in range(90)]
    result=0
    for a in range(90):
        for d in range(1,(89-a)//3+1):
            if occupied[a] and occupied[a+d] and occupied[a+2*d] and occupied[a+3*d]:
                assert a+d<45<=a+2*d
                result |= 1<<(d-1)
    return result

known = {}
for menu,qty,left,right in read_tsv("menus.tsv"):
    assert 0<menu<=mask29 and qty>0 and menu not in known
    known[menu]=(qty,left,right)
actual=Counter()
histogram=[0]*29
last=(-1,-1)
fingerprint=0
seen=0
with trace.open("rb") as stream:
    while page:=stream.read(16*32768):
        for left,inward in struct.iter_unpack("<QQ",page):
            assert (left,inward)>last and left<=mask45 and inward<=mask45
            assert left.bit_count()==21 and inward.bit_count()==20
            last=(left,inward)
            right=reflect(inward)<<45
            menu=0
            for d in range(1,30):
                # Independent construction: intersect the two left sites with a
                # shifted required pair of right sites, at their physical offsets.
                left_pair=left & (left>>d)
                right_pair=right & (right>>d)
                starts=left_pair & (right_pair>>(2*d))
                if starts:
                    if not menu:
                        a=(starts&-starts).bit_length()-1
                        histogram[d-1]+=1
                        fingerprint+=left+97*inward+193*a+d
                    menu|=1<<(d-1)
            assert menu in known
            if menu not in actual: assert known[menu][1:]==(left,inward)
            actual[menu]+=1
            seen+=1
assert seen==count and len(known)==len(actual)
assert all(actual[m]==data[0] for m,data in known.items())
original=[144193,133276,198232,290978,169217,218167,226690,274417,353059,288930,150162,61152,55733,56896,38550,61183,43133,19340,54837,31166,13537,5801,2174,1325,118,20,7,1,0]
assert histogram==original and fingerprint%(1<<64)==18315422863504416149

chosen=[]
for mask,qty,left,right in read_tsv("minimal.tsv"):
    assert mask in known and known[mask]==(qty,left,right)
    assert explicit(left,right)==mask
    assert all((n&mask)!=n and (n&mask)!=mask for n in chosen)
    chosen.append(mask)
assert chosen==sorted(chosen,key=lambda m:(m.bit_count(),m))
assert all(any((m & n)==n for n in chosen) for m in actual)
mandatory=0
for m in chosen:
    if m.bit_count()==1: mandatory|=m
known_singletons=sum(1<<(d-1) for d in [5,19,20,23,24,25])
assert mandatory & known_singletons == known_singletons

recorded=[m for (m,) in read_tsv("optimal.tsv")]
assert recorded and recorded==sorted(set(recorded))
size=recorded[0].bit_count()
assert all(m.bit_count()==size and m & mandatory == mandatory and all(m & v for v in chosen) for m in recorded)
# Independent of the C++ upward-subset transform: branch on the least
# uncovered row and split siblings by the first available selected difference.
best=size
winners=set()
branch_nodes=0
def search(selected,available,rows):
    global best,branch_nodes,winners
    branch_nodes+=1
    current=selected.bit_count()
    if current>best: return
    if not rows:
        if current<best: best=current;winners=set()
        winners.add(selected)
        return
    first=0
    width=30
    occupied=0
    packed=0
    for row in rows:
        allowed=row&available
        if not allowed: return
        length=allowed.bit_count()
        if length<width: width=length;first=allowed
        if not occupied&allowed:
            occupied|=allowed
            packed+=1
            if current+packed>best: return
    while first:
        bit=first & -first
        first^=bit
        available&=~bit
        search(selected|bit,available,[m for m in rows if not m&bit])
search(mandatory,mask29^mandatory,[m for m in chosen if not m&mandatory])
assert best==size and sorted(winners)==recorded
def steps(m): return [d for d in range(1,30) if m & (1<<(d-1))]
receipt={"rows":seen,"distinct_menus":len(actual),"minimal_menus":len(chosen),
         "forced_steps":steps(mandatory),"optional_subsets":1<<(29-mandatory.bit_count()),
         "minimum":best,"minimizers":len(winners),"first_minimizer":steps(recorded[0]),
         "independent_branch_nodes":branch_nodes,"minimum_menu_size":min(m.bit_count() for m in known),
         "maximum_menu_size":max(m.bit_count() for m in known),"first_difference_counts":histogram,
         "trace_sha256":hashlib.sha256(trace.read_bytes()).hexdigest()}
(root/"optimization.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
