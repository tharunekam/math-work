"""Produce a deterministic catalogue of geometric clauses with checked source proofs and images."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from residual_rup import read_inputs,replay
from discharge import derive


class MotifCatalogue:
    def __init__(self,root,verify_images=False):
        self.base,_,_=read_inputs(root/"inputs")
        self.n=len(self.base)-142
        self.geo=self.base[:self.n]
        self.lookup={frozenset(c):i for i,c in enumerate(self.geo,1)}
        self.sources={}
        self.patterns={}
        motifs=root/"motifs"
        for f in sorted(motifs.glob("seed-*.json.gz")):
            name=f.name
            if (motifs/"windows"/name).is_file():
                f=motifs/"windows"/name
            record=json.loads(gzip.decompress(f.read_bytes()))
            seed=record["seed"]
            trace=record["geometric_steps"]
            assert record["original_family_clause_count"]==self.n
            replay(self.geo,seed,trace)
            used={h for _,hs in trace for h in hs if h<=self.n}
            support={abs(v) for h in used for v in self.geo[h-1]}
            support.update(seed)
            support.update(abs(v) for c,_ in trace for v in c)
            lo,hi=record.get("verified_window",(1,278))
            assert lo<=min(support)<=max(support)<=hi
            idx=record["from_ledger_index"]
            self.sources[idx]=(seed,trace,sorted(used))
            for sign,begin,end in ((1,1-lo,278-hi),(-1,hi+1,lo+278)):
                for offset in range(begin,end+1):
                    pattern=tuple(sorted(sign*v+offset for v in seed))
                    assert 1<=pattern[0]<=pattern[-1]<=278
                    if pattern in self.patterns:
                        continue
                    if verify_images:
                        for h in used:
                            actual=frozenset(self.move(v,sign,offset) for v in self.geo[h-1])
                            assert actual in self.lookup
                    self.patterns[pattern]=(idx,sign,offset)
        self.seeds=sorted(self.patterns)
        self.clauses=[tuple(-v for v in seed) for seed in self.seeds]

    @staticmethod
    def move(v,sign,offset):
        x=sign*abs(v)+offset
        assert 1<=x<=278
        return x if v>0 else -x

    def original_proof(self,which):
        seed=self.seeds[which]
        idx,sign,offset=self.patterns[seed]
        original,steps,used=self.sources[idx]
        move=lambda v:self.move(v,sign,offset)
        images={h:self.lookup[frozenset(map(move,self.geo[h-1]))] for h in used}
        transformed_seed=list(map(move,original))
        transformed=[[list(map(move,c)),[images[h] if h<=self.n else h for h in hs]] for c,hs in steps]
        proof=derive(self.base,self.n,transformed_seed,transformed)
        target=self.clauses[which]
        if tuple(proof[-1][0])!=target:
            last=len(self.base)+len(proof)
            proof.append([list(target),[last]])
        return proof

    def records(self):
        return [{"clause":list(c),"case":idx,"sign":s,"offset":a}
                for c,seed in zip(self.clauses,self.seeds)
                for idx,s,a in [self.patterns[seed]]]


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("root",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    catalogue=MotifCatalogue(a.root,verify_images=True)
    b=(json.dumps(catalogue.records(),separators=(",",":"))+"\n").encode()
    a.output.write_bytes(b)
    print(len(catalogue.sources),len(catalogue.seeds),hashlib.sha256(b).hexdigest())
