"""Check the full-shape correction stream against the archived node cutoffs."""
import hashlib
import json
from pathlib import Path
from complete_high_trace import Trace,BASE,sha_file


def main():
    report=json.loads((BASE/"complete_high_encoding.receipt.json").read_text())
    raw=(BASE/"complete_high_sparse.bin").read_bytes()
    assert hashlib.sha256(raw).hexdigest()==report["frozen_shape_sparse_sha256"]
    length=report["frozen_shape_sparse_bits"];at=0
    def bit():
        nonlocal at
        assert at<length
        v=(raw[at//8]>>(at%8))&1;at+=1
        return v
    def field(width):
        return sum(bit()<<j for j in range(width))
    t=Trace();t.load()
    current=-1;count=0
    digest=hashlib.sha256()
    while at<length:
        w=0
        while not bit():w+=1
        current+=(1<<w)+field(w)
        assert current<t.n
        N=3 if current==0 else t.incoming[current]+1
        if bit():U=N+(field(8)<<field(6))
        else:U=N
        assert U==t.upper[current]
        digest.update(f"{current},{N},{U}\n".encode());count+=1
    bc=report["boundary_counts"]
    assert count==sum(bc.get(cat,0) for cat in ("rejected","larger","smaller"))
    states=json.loads((BASE/"complete_high_boundary_exceptions.json").read_text())
    ids=set()
    for s in states:
        i=s["id"];path=[];j=i
        while j:
            path.append(t.incoming[j]);j=t.parent[j]
        expected_N=3 if i==0 else t.incoming[i]+1
        assert s["X"]==path+[23,137,547] and s["N"]==expected_N and s["U"]==t.upper[i]
        assert i not in ids and s["reason"] in ("rejected","larger")
        ids.add(i)
    out={"whole_shape_corrections_decoded":count,"whole_shape_records_sha256":digest.hexdigest(),
         "all_corrected_U_match_frozen_archive":True,"pruned_state_overrides_verified":len(ids),
         "source_sha256":sha_file(Path(__file__)),
         "encoding_receipt_sha256":sha_file(BASE/"complete_high_encoding.receipt.json"),
         "lean_verified":False}
    (BASE/"complete_high_sparse_decode.receipt.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    main()
