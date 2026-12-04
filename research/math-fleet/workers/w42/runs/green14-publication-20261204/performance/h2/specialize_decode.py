"""Build exact board-point and predecoded progression lookups for the two H2 alternatives."""
import hashlib
import json
import re
from pathlib import Path

here=Path(__file__).resolve().parent
source=next((here.parent/'green14_h2_direct/proofs').glob('*.lean'))
source_text=source.read_text()
hash_bytes=lambda data:hashlib.sha256(data).hexdigest()
assert hash_bytes(source.read_bytes())=='384fb48cb19932700fbc94b0a0820e20256df47235a2209847d87dc771441100'
points={1<<(4*p):p for p in range(218)}
rows={1<<(4*((d-1)*218+a+14*d)):(a,d) for d in range(1,16) for a in range(218-14*d)}
rails=int(re.search(r'private def rails : Nat := (0x[0-9a-f]+)',source_text)[1],16)
assert sum(rows)==rails
original=int(re.search(r'private def decode : Nat := (0x[0-9a-f]+)',source_text)[1],16)
def old_index(x):
    return (original>>(12*((x&-x)%6547)))&4095
def old_row(x):
    i=old_index(x);d=i//218+1
    return max(0,i%218-14*d),d
assert old_index(0)==0 and old_row(0)==(0,1)
assert all(old_index(x)==p for x,p in points.items())
assert all(old_row(x)==v for x,v in rows.items())
# The first modulus with an injective, nonzero residue for 16**p for all 218 points.
mod=next(m for m in range(218,6548) if len({x%m for x in points}|{0})==len(points)+1)
assert mod==443
pm={x%mod:p for x,p in points.items()};rm={x%6547:(16*a+d) for x,(a,d) in rows.items()}
assert 0 not in pm and 0 not in rm and len(rm)==1590
pm[0]=0;rm[0]=1
def packed(table,width):
    assert all(0<=field<(1<<width) for field in table.values())
    return sum(v<<(width*k) for k,v in table.items())
pbits=packed(pm,8);rbits=packed(rm,12)
new=f"""private def pointDecode : Nat := 0x{pbits:x}

private def rowDecode : Nat := 0x{rbits:x}

private def firstBit (x : Nat) : Nat :=
  x ^^^ (x &&& (x-1))

private def readRow (m : Nat) : Nat × Nat :=
  let entry := (rowDecode >>> (12 * (firstBit m % 6547))) &&& 4095
  (entry >>> 4, entry &&& 15)

private def readPoint (m : Nat) : Nat :=
  (pointDecode >>> (8 * (firstBit m % {mod}))) &&& 255

"""
def replace(text):
    start=text.index('private def decode : Nat')
    end=text.index('private def bases : Array Nat',start)
    assert text[start:end].strip()==source_text[source_text.index('private def decode : Nat'):source_text.index('private def bases : Array Nat')].strip()
    rewritten=text[:start]+new+text[end:]
    assert not re.search(r'\b(?:findIndex|decode)\b',rewritten)
    return rewritten
def identity(path):
    b=path.read_bytes()
    return dict(path=path.relative_to(here).as_posix(),bytes=len(b),sha256=hash_bytes(b),
                git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
outputs=[]
for v,base in [('decode-only',source),('selector-and-decode',here/'alternative'/source.name)]:
    dest=here/v/source.name;dest.parent.mkdir(exist_ok=True);dest.write_text(replace(base.read_text()))
    body=dest.read_text()
    # Parse emitted constants and parameters independently, including the two zero cases.
    ptab=int(re.search(r'private def pointDecode : Nat := (0x[0-9a-f]+)',body)[1],16)
    rtab=int(re.search(r'private def rowDecode : Nat := (0x[0-9a-f]+)',body)[1],16)
    rmatch=re.search(r'let entry := \(rowDecode >>> \((\d+) \* \(firstBit m % (\d+)\)\)\) &&& (\d+)\n  \(entry >>> (\d+), entry &&& (\d+)\)',body)
    rwidth,rmod,rmask,rshift,dmask=map(int,rmatch.groups())
    pmatch=re.search(r'\(pointDecode >>> \((\d+) \* \(firstBit m % (\d+)\)\)\) &&& (\d+)',body)
    pwidth,pmod,pmask=map(int,pmatch.groups())
    def first(m):
        return m^(m&max(0,m-1))
    def point_lookup(m):
        return (ptab>>(pwidth*(first(m)%pmod)))&pmask
    def row_lookup(m):
        digit=(rtab>>(rwidth*(first(m)%rmod)))&rmask
        return digit>>rshift,digit&dmask
    for flags,new_lookup,old_lookup in ((points,point_lookup,old_index),(rows,row_lookup,old_row)):
        assert new_lookup(0)==old_lookup(0)
        suffix=0
        for flag in sorted(flags,reverse=True):
            suffix|=flag
            assert first(suffix)==flag and first(flag)==flag
            assert old_lookup(flag)==new_lookup(flag)==new_lookup(suffix)==old_lookup(suffix)==flags[flag]
    assert (dest.stat().st_size<=524288)
    outputs.append(identity(dest))
report={'original_sha256':hash_bytes(source.read_bytes()), 'outputs':outputs, 'point_modulus':mod,
        'original_shared_table_bits':original.bit_length(),'point_table_bits':pbits.bit_length(),'row_table_bits':rbits.bit_length(),
        'verified_one_hot_points':len(points),'verified_one_hot_progression_rows':len(rows),
        'verified_suffix_masks':len(points)+len(rows),'zero_values':{'point':0,'row':[0,1]},
        'exact_domain_argument':[
        'firstBit selects the least one-bit, and gives zero for zero. Every selected-row mask is a subset of rails; rails was recomputed from all 1,590 valid a,d pairs. Every readPoint row mask is an intersection with a valid 15-term progression, whose positions are in [0,217]. readRow(0) gives (0,1), also a valid progression. Equality for zero and every one-hot point/row establishes equality for every subset, including ties, in the reachable domains.',
        'The original 6,547-slot modulo convention is retained for rows. A 12-bit row-table item directly represents a*16+d; all starts lie in 0..203 and steps in 1..15. The 8-bit point table uses modulus 443, whose 218 residues are injective and nonzero. Each emitted field was independently read back and compared with the original table and the row/point obtained directly from the mathematical board.',
        'Action.Sound and raw_sound retain their original definitions; the checker still validates a proposed row, candidate point and singleton equality. No compiler primitive, solver, proof axiom, external oracle, omitted case, or resource-limit increase was introduced.'],
        'scope':'No Lean kernel run or wall-time result for either alternative. Right-shift operand sizes and eliminated divisions are concrete changes, not linear speedup estimates.'}
(here/'decode-equivalence.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('exact_domain_argument','scope')},indent=2))
