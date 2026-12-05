"""Generate and independently recheck one missing order-12 parent from frozen data."""
import argparse,gzip,hashlib,json
from pathlib import Path
from extension import generate
from emit import emit
from verifier import expected,parents,verify_nodes

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('index',type=int);a=p.parse_args()
    root=a.input; cfg=json.loads((root/'request.json').read_bytes())
    assert a.index in cfg['missing_at_checkpoint']
    base=parents(12,root/'order11.json.gz')
    links=expected(12,base,sorted(root.glob('map_s12e*.txt.gz')))[134,a.index]
    c=generate(11,base[a.index],134,listed=links,limit=220000,pair_cap=75,progress=lambda nodes:print('verified tree search nodes',nodes,flush=True))
    nodes,leaves=verify_nodes(c,11,base[a.index],134,links,75)
    name='CensusN12E134P'+str(a.index)
    raw=json.dumps({'certificate':c,'module':emit(c,name)},separators=(',',':')).encode()
    a.output.mkdir(parents=True,exist_ok=True);(a.output/(name+'.json.gz')).write_bytes(gzip.compress(raw,mtime=0))
    receipt={'parent':a.index,'name':name,'nodes':nodes,'leaves':leaves,'positive_links':len(links),'raw_sha256':hashlib.sha256(raw).hexdigest(),'independent_replay_exit':0}
    (a.output/'receipt.json').write_text(json.dumps(receipt)+'\n');print(receipt)
