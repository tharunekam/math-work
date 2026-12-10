"""Recompute the exact E107 case 373 packed certificate from its Lean literals.

Usage: python3 audit-packed373.py [path/to/E107Bounded373A639.lean] [recovery-directory]
Defaults to the source file and recovery JSON in the current directory.
This is an arithmetic consistency check only, not a Lean proof or checker.
"""
import sys, json, hashlib, re
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python without optimization so all checks remain enabled.")
lean_path = Path(sys.argv[1]) if len(sys.argv)>1 else Path('E107Bounded373A639.lean')
root = Path(sys.argv[2]) if len(sys.argv)>2 else Path('.')
def sha256(b):
    return hashlib.sha256(b).hexdigest()
def bind(b):
    return dict(bytes=len(b), sha256=sha256(b), git_blob=hashlib.sha1(
        b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest())
def compact(v):
    return json.dumps(v,separators=(',',':')).encode()
inputs={}
def load(name, expected):
    b=(root/name).read_bytes()
    inputs[name]=bind(b)
    assert inputs[name]['git_blob']==expected, name
    return json.loads(b)
source=lean_path.read_bytes()
inputs[lean_path.name]=bind(source)
assert inputs[lean_path.name]['git_blob']=='a70f7157b700686a1ed5028adcd0bf92cdfd393b'
s=source.decode()
raw=load("base373.json","56c79387827853bb20e73cc956d4edf8959132fc")
pruned=load("pruned373.json","f4ecc8f5546850792774821a0460203cccce6211")
expected=load("learned373.json","2ac2551e2298eddb9962c925ba85210874644123")
assert len(raw)==9538 and pruned['index']==373 and pruned['word']==5461
assert pruned['units']==[2,213,394,551,682,793,882,955,1010,1053,1082,1103,1114,1121]
assert 'caseDB (ofReader 9538 packedClause) (E107Copy91.unitsAt 373)' in s
assert len(expected)==len(pruned["parents"])==1499
def clause(row):
    z=[0,0]
    for lit in row:
        assert 0<=lit<4095
        z[lit&1] |= 1<<(lit//2)
    assert not (z[0]&z[1])
    return tuple(z)
base=[clause(row) for row in raw]+[clause([u]) for u in pruned['units']]
assert len(base)==9552

# Each first chunk component selects a 12-bit offset, measured in fields.
# Each second component contains 12-bit (literal + 1) fields terminated by 0.
chunks=re.findall(r'if i = (\d+) then \((0x[0-9a-f]+), (0x[0-9a-f]+)\)',s)
assert len(chunks)==24
assert 'unpack 72 (pair.2 >>> (12 * pos))' in s
recovered=[]
offsets=[]
for j,(idx,asrc,bsrc) in enumerate(chunks):
    assert int(idx)==j
    a,b=int(asrc,16),int(bsrc,16)
    arebuilt=brebuilt=position=0
    for i in range(min(64,1499-j*64)):
        pos=(a>>(12*i))&4095
        assert pos==position
        arebuilt |= pos<<(12*i)
        offsets.append(pos)
        row=[]
        fields=b>>(12*pos)
        for _ in range(72):
            w=fields&4095
            fields >>= 12
            if not w: break
            row.append(w-1)
            brebuilt |= w<<(12*position)
            position+=1
        else:
            raise AssertionError("unpack fuel exhausted")
        position+=1
        assert row==expected[64*j+i]
        recovered.append(row)
    assert (a,b)==(arebuilt,brebuilt)
assert len(recovered)==1499 and compact(recovered)==(root/'learned373.json').read_bytes()
predicted=[clause(row) for row in recovered]

# Decode and re-encode the low 23-bit header and all 26-bit continuation cuts.
blocks=re.findall(r'private def rows(\d+) : List Nat := \[([^\]]*)\]',s)
assert len(blocks)==47
assert 'let p := (z >>> 15) &&& 2047' in s
assert 'if z &&& 16384 = 0 then c.cut d p else d.cut c p' in s
assert 'chain k ((z >>> 14) &&& 511) (z >>> 23) (fetch k (z &&& 16383))' in s
db=base.copy()
parents=[]
code_le32=hashlib.sha256()
row_le=hashlib.sha256()
masks=hashlib.sha256()
ncuts=forward=reverse=max_pivot=max_bits=max_cuts=0
block_stats=[]
for j,(idx,body) in enumerate(blocks):
    assert int(idx)==j and re.fullmatch(r'(?:\s*0x[0-9a-f]+,?)+\s*',body)
    data=[int(word,16) for word in re.findall(r'0x[0-9a-f]+',body)]
    assert len(data)==min(32,1499-32*j)
    start=len(db)
    assert (f'private theorem ok{j} : checks {start} rows{j} = true := by decide +kernel') in s
    assert (f'have h{j+1} : Known v {start+len(data)} := extend h{j} ok{j}') in s
    block_cuts=0
    for number in data:
        dest=len(db)
        seed=number&16383
        count=(number>>14)&511
        z=number>>23
        assert seed<dest and count>0
        max_bits=max(max_bits,number.bit_length())
        max_cuts=max(max_cuts,count)
        rebuilt=seed+(count<<14)
        ids=[seed]
        current=db[seed]
        for i in range(count):
            code=z&((1<<26)-1)
            z >>= 26
            parent=code&16383
            swap=(code>>14)&1
            pivot=(code>>15)&2047
            assert parent<dest
            ids.append(parent)
            other=db[parent]
            left=current[0]&other[1]
            right=current[1]&other[0]
            assert left.bit_count()+right.bit_count()==1
            assert swap==int(left==0) and (left|right)==1<<pivot
            a,b=(other,current) if swap else (current,other)
            bit=1<<pivot
            current=((a[0]^bit)|b[0],a[1]|(b[1]^bit))
            rebuilt |= (parent+(swap<<14)+(pivot<<15))<<(23+26*i)
            max_pivot=max(max_pivot,pivot)
            reverse+=swap
            forward+=1-swap
            ncuts+=1
            block_cuts+=1
            code_le32.update(code.to_bytes(4,'little'))
        assert z==0 and rebuilt==number
        row_le.update(number.to_bytes((23+26*count+7)//8,'little'))
        assert ids==pruned['parents'][dest-9552]
        assert current==predicted[dest-9552]
        assert (current==(0,0))==(dest==11050)
        parents.append(ids)
        db.append(current)
        masks.update(current[0].to_bytes(256,'little')+current[1].to_bytes(256,'little'))
    block_stats.append(dict(block=j,start=start,stop=len(db),cuts=block_cuts))
assert compact(dict(pruned, parents=parents))==(root/'pruned373.json').read_bytes()
assert len(db)==11051 and db[-1]==(0,0)
assert 'private theorem terminal : atId 11050 = Fleet107.empty := by decide +kernel' in s
assert 'have he := h47 11050 (by decide)' in s
assert forward+reverse==ncuts==61188
assert sum(len(row) for row in parents)==62687
result=dict(session='sess-20261210-0037-a639',case_index=373,word=5461,inputs=inputs,
    units=pruned['units'],base_rows=len(raw),initial_size=len(base),steps=len(recovered),
    learned_chunks=len(chunks),max_offset=max(offsets),max_decoded_width=max(map(len,recovered)),
    offsets_and_literal_fields_repacked=True,blocks=len(blocks),all_ground_check_starts_verified=True,
    all_extension_bounds_verified=True,all_header_and_cut_fields_repacked=True,
    orientation='low 14 bits parent id, bit 14 swap, bits 15..25 pivot',
    references=sum(map(len,parents)),cuts=ncuts,forward=forward,swapped=reverse,max_pivot=max_pivot,
    max_parent=max(map(max,parents)),max_cuts_per_row=max_cuts,max_header_and_cuts_bits=max_bits,
    final_id=len(db)-1,final_masks=list(db[-1]),
    ordered_cuts_le32_sha256=code_le32.hexdigest(),
    ordered_header_and_cuts_per_row_little_endian_byte_padded_sha256=row_le.hexdigest(),
    ordered_result_pos_neg_each_256_bytes_le_sha256=masks.hexdigest(),
    decoded_literals_json_sha256=sha256(compact(recovered)),
    decoded_parents_json_sha256=sha256(compact(parents)),
    block_stats=block_stats,lean_checker_run=False,registered_problem_solved=False)
print(json.dumps(result,indent=2))
