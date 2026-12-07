"""Count the support lines outside all four remaining native geometries, with physical labels."""
from pathlib import Path
from itertools import combinations
import ast,hashlib,json,re,struct
root=Path(__file__).resolve().parent
text=(root/'NativeNormal891.lean').read_text()
hosts=[set(x) for x in ast.literal_eval(re.search(r'def finalHosts.*?:= (\[\[.*?\]\])',text,re.S)[1])][1:]
def vector(x):
    return tuple((x//(3**j))%3 for j in range(7))
def number(a):
    return sum(v*3**j for j,v in enumerate(a))
def rawsum(a,b):
    return number(((x+y)%3 for x,y in zip(vector(a),vector(b))))
def opposite(a):
    return rawsum(a,a)
def canon(a):
    return min(a,opposite(a))
axes={x for x in range(1,2187) if canon(x)==x}
core=set.intersection(*hosts)
assert core=={45,263,281,299} and all(a&b==core for a,b in combinations(hosts,2))
lines={tuple(sorted([a,b,canon(rawsum(a,b)),canon(rawsum(a,opposite(b)))])) for a in core for b in axes-{a}}
assert all(len(set(line))==4 for line in lines) and len(lines)==1453
inside={line for line in lines if any(set(line)<=h for h in hosts)}
excluded=lines-inside
assert len(inside)==49 and len(excluded)==1404
def signed(lines):
    return {2187*min(x for x in line if x!=h)+sign for line in lines for h in line for sign in [h,opposite(h)]}
def sha(keys):
    return hashlib.sha256(b''.join(struct.pack('<I',k) for k in sorted(keys))).hexdigest()
def dot(x):
    return sum(a*b for a,b in zip(vector(1173),vector(x)))%3
transverse={line for line in excluded if any(dot(x) for x in line)}
assert len(transverse)==972 and len(excluded-transverse)==432
report={'scope':'bare specimen 323 with D112=1637 and D889=261','ordinary_line':sorted(core),'feasible_vector_host_ids':[1205,1208,111334,112844],
        'all_meeting_support_lines':len(lines),'in_at_least_one_remaining_host':len(inside),'outside_every_remaining_host':len(excluded),
        'all_excluded_normalized_families':len(signed(excluded)),'complete_excluded_arm_cells':3*len(signed(excluded)),
        'outside_normal1173_excluded_families':len(signed(transverse)),'inside_normal1173_excluded_families':len(signed(excluded-transverse)),
        'canonical_key_sha256_le32':sha(signed(excluded)),'outside_hyperplane_sha256_le32':sha(signed(transverse)),
        'interpretation':'Necessary geometry-only upper domain. Existing signed-table information already excludes further families on the 49 inside lines.'}
print(json.dumps(report,indent=2))
