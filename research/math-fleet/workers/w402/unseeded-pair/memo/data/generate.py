from pathlib import Path
import hashlib,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"iso-memo"))
from verify_memo import unpack

CHUNK_BYTES=256

def lookup(name,data):
    values=[int.from_bytes(data[i:i+CHUNK_BYTES],"little") for i in range(0,len(data),CHUNK_BYTES)]
    def tree(lo,hi,indent):
        if hi-lo==1:
            return "0x"+format(values[lo],"x")
        mid=(lo+hi)//2
        return f"if index < {mid} then\n{indent}  {tree(lo,mid,indent+'  ')}\n{indent}else\n{indent}  {tree(mid,hi,indent+'  ')}"
    body=tree(0,len(values),"    ")
    return f"noncomputable def {name} (index : Nat) : Nat :=\n  if index < {len(values)} then\n    {body}\n  else 0\n",values

def main():
    out=Path(__file__).resolve().parent
    original=out.parent/"iso-memo"
    pivots=(original/"case14.bin").read_bytes()
    references=(original/"case14.per").read_bytes()
    aliases=unpack(references)
    retained=sorted({previous for previous,_ in aliases.values()})
    retained_mask=sum(1<<position for position in retained)
    pivot_source,pivot_values=lookup("pivotWord",pivots)
    reference_source,reference_values=lookup("referenceWord",references)
    for data,values in [(pivots,pivot_values),(references,reference_values)]:
        reconstructed=b"".join(x.to_bytes(CHUNK_BYTES,"little") for x in values)[:len(data)]
        assert reconstructed==data
    physical=json.loads((original/"physical-14.json").read_bytes())
    source="import Init\n\nnamespace W402.MemoData\n\n"
    source+=f"def chunkBytes : Nat := {CHUNK_BYTES}\ndef nodeCount : Nat := {physical['nodes']}\n"
    source+=f"def pivotBytes : Nat := {len(pivots)}\ndef referenceBytes : Nat := {len(references)}\n\n"
    source+=pivot_source+"\n"+reference_source+"\n"
    source+=f"noncomputable def retainedMask : Nat := 0x{retained_mask:x}\n"
    source+="noncomputable def retain (position : Nat) : Bool := retainedMask.testBit position\n\nend W402.MemoData\n"
    path=out/"GraphMemoData.lean"
    path.write_text(source)
    meta=dict(original_case=14,node_count=physical["nodes"],pivot_bits=physical["bits"],
        pivot_sha256=hashlib.sha256(pivots).hexdigest(),reference_sha256=hashlib.sha256(references).hexdigest(),
        reference_records=len(aliases),cache_entries=len(retained),chunk_bytes=CHUNK_BYTES,
        pivot_chunks=len(pivot_values),reference_chunks=len(reference_values),last_reference_position=max(aliases),
        source_bytes=path.stat().st_size,source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        retained_bits=retained_mask.bit_length(),reconstruction="Every byte of both original streams matched after chunking")
    (out/"graph-data.json").write_text(json.dumps(meta,indent=2)+"\n")
    print(json.dumps(meta),flush=True)

if __name__=="__main__":
    main()
