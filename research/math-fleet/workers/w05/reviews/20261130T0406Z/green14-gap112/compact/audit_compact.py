from pathlib import Path
import csv
import hashlib
import io
import json
import re
import subprocess
import tempfile

base = Path(__file__).resolve().parents[1]
leaf = base / 'green112-independent'
auditdir = Path(__file__).resolve().parent
digest = lambda b: hashlib.sha256(b).hexdigest()
original = (base / 'fleet-handoffs/Green14W315Gap112.lean').read_bytes()
include = (leaf / 'CompressedSplitHints.lean.inc').read_bytes()
retained = (leaf / 'retained-hints.bin').read_bytes()

def words(source):
    block = re.search(rb'private def splitHints : Array Nat := #\[(.*?)\]', source, re.S)[1]
    return [int(t.strip(), 0) for t in block.split(b',')]

original_bytes = b''.join(i.to_bytes(128, 'little') for i in words(original))
compressed = words(include)
assert len(original_bytes) == len(retained) == 131072 and len(compressed) == 1024
decoded = bytearray()
for w in compressed:
    mask = int.from_bytes((w % (1 << 128)).to_bytes(16, 'little'), 'little')
    count = mask.bit_count()
    payload = (w >> 128).to_bytes(count, 'little')
    k = 0
    for j in range(128):
        if mask & (1 << j):
            decoded.append(payload[k])
            k += 1
        else:
            decoded.append(0)
    assert k == count
assert decoded == retained

# Read the actual Lean SWAR constants and independently check rank at every stored point.
rank = include[include.index(b'private def hintRank128'):include.index(b'private def splitHint (')]
a,b1,b2,c,d = [int(v,16) for v in re.findall(rb'0x([a-f0-9]+)',rank)]
assert b1 == b2
for pos in range(len(retained)):
    word = compressed[pos//128]
    bit = pos % 128
    if not (word >> bit) & 1:
        continue
    prefix = word % (1 << bit)
    x = prefix - ((prefix >> 1) & a)
    x = (x & b1) + ((x >> 2) & b2)
    x = (x + (x >> 4)) & c
    got = ((x * d) >> 120) % 256
    assert got == prefix.bit_count()
    assert (word >> (128 + 8 * got)) % 256 == retained[pos]
assert b'if 131072 \xe2\x89\xa4 i then 0 else' in include
assert all(a == b or b == 0 for a,b in zip(original_bytes,retained))

# Use the native model's exact original state graph, instrumenting only its final split-index output.
# This yields one positive byte for the actual selected point at every visited split, including defaults.
prof = (leaf / 'profile.cpp').read_text()
orig = 'std::vector<int> used_hint(131072), retained_hint(131072);'
new = 'std::vector<int> used_hint(131072), retained_hint(131072), chosen(131072);'
assert prof.count(orig) == 1 and prof.count('used_hint[index]=1;') == 1
prof = prof.replace(orig,new).replace('used_hint[index]=1;', 'used_hint[index]=1; chosen[index]=p+1;')
assert prof.count('for(int h : retained_hint) data.put(h);') == 1
prof = prof.replace('for(int h : retained_hint) data.put(h);','for(int h : chosen) data.put(h);')
input_hex, rest = (leaf/'profile-input.txt').read_bytes().split(b'\n',1)
assert bytes.fromhex(input_hex.decode()) == original_bytes
with tempfile.TemporaryDirectory(dir=auditdir) as tmpname:
    tmp = Path(tmpname); cpp = tmp/'choices.cpp'; exe = tmp/'choices'
    cpp.write_text(prof)
    subprocess.run(['g++','-std=c++17','-O2',str(cpp),'-o',str(exe)],check=True)
    reruns = []
    for tag, byt in [('original',original_bytes),('pruned',retained)]:
        chosen_path=tmp/(tag+'.bin')
        run=subprocess.run([str(exe),'--shallow-hints',str(chosen_path)],input=byt.hex().encode()+b'\n'+rest,capture_output=True,check=True)
        choices=chosen_path.read_bytes()
        rows=[[int(v) for k,v in r.items() if k!='seconds'] for r in csv.DictReader(io.StringIO(run.stdout.decode()))]
        reruns.append((choices,rows))
    assert reruns[0]==reruns[1]
choices,rows=reruns[0]
assert len(choices)==len(retained) and len(rows)==215
changed=[i for i,(a,b) in enumerate(zip(original_bytes,retained)) if a!=b]
unused=sum(choices[i]==0 for i in changed)
default=sum(choices[i]!=0 for i in changed)
assert all(original_bytes[i]==choices[i] for i in changed if choices[i])
fixed=base/'green112-foundation/Green14W315Gap112Fixed.lean'
patch=base/'green112-foundation-review/foundation.patch'
comb=subprocess.check_output(['patch','--silent','--output=-',str(fixed),str(patch)])
s=comb.index(b'private def splitHints :'); end=comb.index(b'private def fallback',s)
newfull=comb[:s]+include+comb[end:]
result={'original_candidate_sha256':digest(original),'compressed_source_sha256':digest(include),'retained_sha256':digest(retained),'expanded_original_table_sha256':digest(original_bytes),'finite_lookup_inputs':len(decoded),'embedded_Swar_rank_rechecks':sum(x!=0 for x in retained),'source_new_bytes':len(include),'source_bytes_saved':(end-s)-len(include),'combined_full_sha256_with_foundation_and_endpoint_and_compact_hints':digest(newfull),'combined_bytes':len(newfull),'source_cap_bytes':524288,'native_replay_scope':'One actual chosen-point byte was compared at every reached split with heap index <131072. The same 215 cut starts were used and all out-of-range descendants were stopped before search. All later lookups remain zero by monotonicity of child heap indices.','compared_cut_starts':len(rows),'reached_split_indices_identity':sum(c!=0 for c in choices),'chosen_point_stream_sha256':digest(choices),'per_cut_rows_before_equals_after':True,'native_original_and_compact_actions_in_shallow_replay':sum(r[2] for r in rows),'original_nonzero_hints':sum(x!=0 for x in original_bytes),'kept_hints':sum(x!=0 for x in retained),'removed_hints':len(changed),'removed_reached_defaults':default,'removed_unreached':unused,'result':'Packed source decodes to every pruned value. Effective split choices match on the native search from the 215 concrete cuts. The global hint function intentionally differs at removed entries.','remaining':'The independent replay is native, not proof of any Lean target. A kernel verdict on every selected terminal and root-qualified OMA.solution remains necessary.'}
(auditdir/'COMPACT-HINTS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
