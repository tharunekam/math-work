"""Replay multiple signed-cube proofs directly against the original H4 truth table constraints."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json,struct,sys
ROOT=Path(__file__).resolve().parent
HIT=ROOT.parent.parent
CNF=HIT.parent.parent/'certificate/h4.cnf'
HASH='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
class Verify:
    def __init__(self):
        assert sha256(CNF.read_bytes()).hexdigest()==HASH
        self.pos=[];self.pair=[0]*278;self.third={};self.blue=0
        for line in CNF.read_text().splitlines()[1:]:
            c=tuple(map(int,line.split()[:-1]))
            if min(c)>0:
                self.pos.append(sum(1<<(v-1) for v in c));continue
            assert max(c)<0
            t=[-v-1 for v in c]
            if len(t)==1:self.blue|=1<<t[0]
            elif len(t)==2:
                a,b=t;self.pair[a]|=1<<b;self.pair[b]|=1<<a
            else:
                assert len(t)==3
                for i in range(3):
                    a,b=t[(i+1)%3],t[(i+2)%3]
                    self.third[a,b]=self.third.get((a,b),0)|(1<<t[i]);self.third[b,a]=self.third[a,b]
    def place(self,v,r,b):
        assert not((r|b)>>v&1)
        b|=self.pair[v];q=r
        while q:
            t=q&-q;q-=t;b|=self.third.get((v,t.bit_length()-1),0)
        assert not(b&r)
        return r|1<<v,b
    def check(self,cube,raw):
        assert len(raw)%2==0;pointer=0;stats=Counter()
        def visit(r,b):
            nonlocal pointer
            x=struct.unpack_from('<H',raw,pointer)[0];pointer+=2
            assert 1<=x<=len(self.pos)
            edge=self.pos[x-1];assert not(edge&r)
            avail=edge&~b;n=avail.bit_count()
            stats['conflicts' if n==0 else 'forced' if n==1 else 'branches']+=1
            while avail:
                t=avail&-avail;avail-=t
                visit(*self.place(t.bit_length()-1,r,b))
                b|=t
        r=0;b=self.blue
        assert len(cube)==len(set(map(abs,cube))) and all(1<=abs(v)<=278 for v in cube)
        for v in cube:
            if v<0:b|=1<<(-v-1)
        for v in cube:
            if v<0:continue
            if b>>(v-1)&1:
                assert not raw;return {'immediate_guard_conflict':1}
            r,b=self.place(v-1,r,b)
        visit(r,b);assert pointer==len(raw)
        return dict(stats)

def main():
    pack=ROOT/sys.argv[1];index=json.loads((pack/'index.json').read_text())
    blob=(pack/'original-geometric.bin').read_bytes();assert sha256(blob).hexdigest()==index['blob_sha256']
    ledger=json.loads((ROOT.parent/index['frozen_snapshot']/'obligations.json').read_text())
    rawledger=(ROOT.parent/index['frozen_snapshot']/'obligations.json').read_bytes()
    assert sha256(rawledger).hexdigest()==index['obligations_sha256']
    verifier=Verify();count=0;i=0;stats=Counter();used=set()
    for row in index['entries']:
        k,n=row['ledger_index'],row['bytes'];assert k not in used;used.add(k)
        result=verifier.check(ledger[k]['cube'],blob[i:i+n]);i+=n
        assert row['proof_stats']==result;stats.update(result);count+=1
    assert i==len(blob)
    print({'externally_replayed_original_refutations':count,'bytes':i,'shape':dict(stats),'complete_outer_refutation':False})
if __name__=='__main__':main()
