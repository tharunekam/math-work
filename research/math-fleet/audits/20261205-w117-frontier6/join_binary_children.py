"""Lift and join two original-RUP refutations with opposite leading guard units."""
import argparse, gzip, hashlib, json, sys
from pathlib import Path

def read(path):
    raw=path.read_bytes()
    return json.loads(gzip.decompress(raw) if path.suffix=='.gz' else raw)

def join(original, left, right):
    assert left["frontier"]==right["frontier"]==6
    assert left["cube"][1:]==right["cube"][1:] and left["cube"][0]==-right["cube"][0]
    assert left["path"][:-1]==right["path"][:-1] and left["path"][-1]=="T" and right["path"][-1]=="F"
    common=left["cube"][1:];base=len(original);boundary=base+len(common)
    output=[];last=[]
    for ticket in [left,right]:
        choice=ticket["cube"][0]
        replay(original,ticket["cube"],ticket["steps"])
        offset=len(output)
        for i,(claim,hs) in enumerate(ticket["steps"],1):
            assert choice not in claim and -choice not in claim
            remapped=[]
            for h in hs:
                if h<=base:remapped.append(h)
                elif h==base+1:continue  # This unit is the new RUP assumption.
                elif h<=boundary+1:remapped.append(h-1)
                else:remapped.append(h-1+offset)
            assert remapped
            output.append(([-choice,*claim],remapped))
        last.append(boundary+len(output))
    output.append(([],last))
    replay(original,common,output)
    return {"frontier":6,"path":left["path"][:-1],"cube":common,"original_clauses":base,
        "base_formula_sha256":left["base_formula_sha256"],"frontier_sha256":left["frontier_sha256"],
        "split_dimension_dimacs":left["cube"][0],"steps":output,
        "method":"Both child proofs lifted over their opposite first guard unit and resolved at the parent"}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('residual',type=Path);p.add_argument('left',type=Path);p.add_argument('right',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
    sys.path.insert(0,str(a.residual))
    from residual_rup import read_inputs,replay
    original,_,_=read_inputs(a.residual/'inputs')
    payload=join(original,read(a.left),read(a.right))
    raw=(json.dumps(payload,separators=(',',':'))+'\n').encode()
    compressed=gzip.compress(raw,compresslevel=6,mtime=0);a.output.write_bytes(compressed)
    print(json.dumps({"path":payload['path'],"cube":payload['cube'],"steps":len(payload['steps']),
        "hints":sum(len(h) for _,h in payload['steps']),"bytes":len(compressed),"sha256":hashlib.sha256(compressed).hexdigest(),"raw_sha256":hashlib.sha256(raw).hexdigest(),
        "children":[{'path':str(p),'file_sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in [a.left,a.right]]}))
