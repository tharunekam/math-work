"""Pack sorted row ranks in independently decodable Rice-coded blocks."""
from pathlib import Path
from hashlib import sha256
import argparse,json,lzma

def encode(ranks):
    gaps=[y-x-1 for x,y in zip([-1]+ranks,ranks)]
    assert min(gaps)>=0
    k=min(range(12),key=lambda b:sum((z>>b)+1+b for z in gaps))
    word=0;at=0
    for g in gaps:
        q,r=divmod(g,1<<k)
        word|=(1+2*r)<<(q+at)
        at+=q+1+k
    check=word;out=[];base=0
    for _ in ranks:
        q=(check^(check-1)).bit_length()-1
        r=(check>>(q+1))% (1<<k)
        v=base+(q<<k)+r
        check>>=q+1+k;base=v+1;out.append(v)
    assert out==ranks and not check
    return len(ranks),k,word,at

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('plan',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    raw=lzma.decompress(a.plan.read_bytes());runs=json.loads(raw)[0];ids=sorted({i for w in runs for i in w});rank={x:i for i,x in enumerate(ids)};assert len(ids)==8779
    a.out.mkdir(exist_ok=True,parents=True);pieces=[];counts=[];datalines=[]
    for run in runs:
        for i in range(0,len(run),128):pieces.append(encode([rank[r] for r in run[i:i+128]]))
    groups=[];start=0;n=0
    for i,(l,*_) in enumerate(pieces):
        if n+l>240 and n:groups.append([start,i-start]);start=i;n=0
        n+=l
    groups.append([start,len(pieces)-start])
    for i in range(0,len(pieces),16):
        datalines.append('private def chunk'+str(i//16)+' : Array (Nat × Nat × Nat) := #['+','.join(f'({l},{k},{w:#x})' for l,k,w,bits in pieces[i:i+16])+']')
    datalines+=['def pages : Array (Array (Nat × Nat × Nat)) := #['+','.join('chunk'+str(i//16) for i in range(0,len(pieces),16))+']']
    source='''import Common
namespace W40RiceTape

def decode (k : Nat) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,base,word =>
    let q := (word ^^^ (word-1)).log2
    let r := (word >>> (q+1)) % (1 <<< k)
    let v := base+(q <<< k)+r
    v::decode k n (v+1) (word >>> (q+1+k))
'''+ '\n'.join(datalines)+'''
def piece (i : Nat) :=
  let (n,k,w) := (((pages[i/16]?).getD #[])[i%16]?).getD (0,0,0)
  decode k n 0 w

def span (start count : Nat) := (List.range count).flatMap fun t => piece (start+t)
end W40RiceTape
'''
    (a.out/'Rice.lean').write_text(source)
    probe='import Rice\nnamespace W40RiceCheck\n'
    flat=[rank[x] for w in runs for x in w];offset=0
    for i,(l,*_) in enumerate(pieces):
        if i in {0,len(pieces)//2,len(pieces)-1}:
            probe+=f'set_option maxRecDepth 20000 in\nexample : W40RiceTape.piece {i} = ['+','.join(map(str,flat[offset:offset+l]))+'] := by decide +kernel\n'
        offset+=l
    probe+='end W40RiceCheck\n';(a.out/'RiceCheck.lean').write_text(probe)
    (a.out/'groups.json').write_text(json.dumps(groups,separators=(',',':'))+'\n')
    report=dict(visits=offset,distinct_rows=len(ids),bits=sum(b for *_,b in pieces),pieces=len(pieces),stages=len(groups),source_bytes=len(source.encode()),source_sha256=sha256(source.encode()).hexdigest(),schedule_sha256=sha256(raw).hexdigest())
    (a.out/'encoding.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
if __name__=='__main__':main()
