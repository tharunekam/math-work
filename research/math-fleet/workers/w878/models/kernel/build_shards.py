"""Generate compact kernel-checkable positive certificates directly from the archived DFS lines."""
import argparse,gzip,hashlib,json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from classify_completions import LABELS,decode
from model_witness import check_witness,incidence_matrix,load_registered

def packed(p):return sum(v << (6*i) for i,v in enumerate(p))
def inverse(p):
    assert sorted(p)==list(range(35))
    return [p.index(i) for i in range(35)]
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('registered',type=Path);ap.add_argument('archive',type=Path);ap.add_argument('out',type=Path)
    ap.add_argument('--shard-size',type=int,default=32);args=ap.parse_args()
    models=load_registered(args.registered);data=json.loads(gzip.decompress(args.archive.read_bytes()))
    if data['heap_vertex_to_bipartite_vertex']!=LABELS:raise ValueError("Heap coordinate table changed")
    records=[]
    for line,t,f,p,l in data['entries']:
        rows=decode(line);assert check_witness(incidence_matrix(rows),{'t':t,'flip':bool(f),'p':p,'l':l},models)
        bits=sum(1<<(35*x+y) for x,row in enumerate(rows) for y in row)
        values=[hex(bits),str(t),'true' if f else 'false',*(hex(packed(v)) for v in [p,inverse(p),l,inverse(l)])]
        records.append('⟨'+','.join(values)+'⟩')
    if len(records)!=1532 or len(set(records))!=1532:raise ValueError("Unexpected positive inventory")
    args.out.mkdir(exist_ok=True,parents=True)
    manifest=[]
    for start in range(0,len(records),args.shard_size):
        end=min(len(records),start+args.shard_size);batch=records[start:end];n=start//args.shard_size
        name=f'PositiveShard{n:03}'
        src='import PositivePacked\n\nnamespace CageWitness.Packed.'+name+'\n'
        src+='set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n'
        src+='def entries : List Entry := [\n  '+',\n  '.join(batch)+']\n'
        src+='theorem accepted : entries.all valid = true := by decide +kernel\n'
        src+='theorem supports (e : Entry) (h : e ∈ entries) : Supports (relation e.bits) :=\n  supports_of_mem entries accepted e h\n'
        src+='end CageWitness.Packed.'+name+'\n#print axioms CageWitness.Packed.'+name+'.supports\n'
        (args.out/(name+'.lean')).write_text(src)
        manifest.append({'module':name,'offset':start,'rows':len(batch),'sha256':hashlib.sha256(src.encode()).hexdigest()})
    (args.out/'shards.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(f'{len(records)} witnesses across {len(manifest)} proof modules')
if __name__=='__main__':main()
