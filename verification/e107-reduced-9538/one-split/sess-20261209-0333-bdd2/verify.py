"""Replay the two resolution chains against the materialized Lean raw-row literals and the canonical case unit bits."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re

def load_rows(path):
    rows=[]
    for line in path.read_text().splitlines():
        m=re.fullmatch(r'private def rows(\d+) : Array \(Array Nat\) := #(.*)',line)
        if m:
            assert int(m[1]) == len(rows)
            rows.extend(json.loads(m[2].replace('#','')))
    assert len(rows)==9538
    return rows

def main():
    p=argparse.ArgumentParser();p.add_argument('packet',type=Path)
    p.add_argument('--candidate',type=Path,default=Path('../e107-fleet/final-best/Hybrid-optimized.lean'))
    p.add_argument('--clauses',type=Path,default=Path('../e107-fleet/NumericRows.lean'))
    p.add_argument('--receipt',type=Path); args=p.parse_args()
    digest=lambda path:sha256(path.read_bytes()).hexdigest()
    data=json.loads(args.packet.read_bytes())
    assert digest(args.candidate)==data['sources']['final']=='af6d6b48dae8b7fcdbd35a570a155189585e9195ecea82a47cf3abfbc35a88c8'
    assert digest(args.clauses)=='be60de9dfdf0d06d75e17e81dc4290580904ea9d846622286a8b72a36a93fcd1'
    src=args.candidate.read_text()
    words=json.loads(re.search(r'private def validWords : Array Nat := #(\[[^\]]+\])',src)[1])
    mask=int(re.search(r'private def compactCaseMask : Nat := (0x[\da-f]+)',src)[1],16)
    pairs=[tuple(map(int,m)) for m in re.findall(r'if w.testBit (\d+) then (\d+) else (\d+)',src[src.index('private def unitsAt'):src.index('private def declared')])]
    assert len(words)==990 and mask.bit_count()==101 and len(pairs)==14
    raw=load_rows(args.clauses);seen=set(); parents=0
    for row in data['rows']:
        i,w,v=(row[k] for k in ('caseIndex','word','pivot'))
        assert i not in seen and words[i]==w and not(mask>>i & 1) and 1<=v<=1925
        seen.add(i);units=[[a if w>>bit & 1 else b] for bit,a,b in pairs]
        for bit,key in [(0,'trueParents'),(1,'falseParents')]:
            db=raw+units+[[2*v+bit]];path=row[key]
            assert len(db)==9553 and path.count(9552)==1
            assert all(type(j) is int and 0<=j<9553 for j in path)
            clause=frozenset(db[path[0]])
            for j in path[1:]:
                other=frozenset(db[j])
                pivots=clause.intersection(k^1 for k in other)
                assert len(pivots)==1, (i,bit,j,clause,other)
                pivot=next(iter(pivots))
                clause=(clause-{pivot}) | (other-{pivot^1})
            assert not clause,(i,bit,clause)
            parents+=len(path)
    receipt={'packet_sha256':digest(args.packet),'source_sha256':data['sources'],'materialized_rows_sha256':digest(args.clauses),
             'case_count':len(seen),'branch_chains_verified':2*len(seen),'parent_indices_replayed':parents,
             'distinct_original_direct_rows':mask.bit_count(),'outside_direct_overlap':0,
             'input_layout':data['rowLayout'],'polarity':data['polarity'],
             'independent_replay':'Each resolution step has exactly one complementary literal and the last resolvent is empty. Python parses the literal row array separately from the JavaScript source generator.'}
    if args.receipt:args.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':main()
