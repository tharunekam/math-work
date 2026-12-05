"""Join all 32 retimed independent child tapes using the signed source split at each of 31 nodes."""
import gzip,hashlib,json,struct
from pathlib import Path
p=Path(__file__).resolve().parent
r=p.parents[1];before=r/'complete-checked';after=p/'incremental-children'
sha=lambda raw:hashlib.sha256(raw).hexdigest()
load=lambda path:json.loads(path.read_text())
formula=sha((r/'input/inputs/formula.cnf').read_bytes())
original='90638bc0fbf45311821926d3380cbcb5050a7cfa8780323ab4fbc5da3cf12515'
result={}
for mode in ['source','small','all']:
    leaves={};families=[]
    def join(tag):
        if len(tag)==6:
            rec=load(after/(tag+'.json'))[mode]
            assert rec['source_sha256']==formula and rec['source_only']==(mode=='source')
            if not families:families.append(rec['extras'])
            assert families[0]==rec['extras']
            old=gzip.decompress((before/(tag+'.ptree.gz')).read_bytes())
            assert sha(old)==rec['source_tree_sha256'] and len(old)==2*rec['original_operations']
            if rec['saved_original_terminals']:
                arc=(after/(tag+'-'+mode+'.ptree.gz')).read_bytes()
                assert sha(arc)==rec['pruned_gz_sha256']
                raw=gzip.decompress(arc)
            else:raw=old
            assert sha(raw)==rec['pruned_sha256'] and len(raw)==2*rec['retained_operations']
            leaves[tag]={k:rec[k] for k in ['original_operations','retained_operations','saved_original_terminals','signed_guard','pruned_sha256']}
            return raw,rec['signed_guard']
        rec=load(before/(tag+'-joined.json'));split=rec['split_dimacs']
        assert rec['source_cnf_sha256']==formula
        yes,yg=join(tag+'T');no,ng=join(tag+'F')
        assert sorted(yg)==sorted([split]+rec['guard']) and sorted(ng)==sorted([-split]+rec['guard'])
        return yes+no+struct.pack('<H',split),rec['guard']
    raw,guard=join('r')
    assert len(leaves)==32 and sum(x['retained_operations'] for x in leaves.values())+31==len(raw)//2
    if mode=='source':assert sha(raw)==original
    info=dict(formula_sha256=formula,base_tree_sha256=original,guard=guard,retained_operations=len(raw)//2,retained_terminals=(len(raw)//2+1)//2,binary_resolutions=(len(raw)//2-1)//2,saved_original_terminals=sum(x['saved_original_terminals'] for x in leaves.values()),assumed_exclusion_cubes=families[0],raw_sha256=sha(raw),leaves=leaves)
    assert info['retained_terminals']+info['saved_original_terminals']==4200127
    if mode=='all':
        arc=gzip.compress(raw,compresslevel=6,mtime=0)
        (p/'whole-parent-pruned-with-conditions.ptree.gz').write_bytes(arc)
        info.update(gzip_sha256=sha(arc),gzip_bytes=len(arc))
    result[mode]=info
    print(mode,info['retained_operations'],info['raw_sha256'],flush=True)
(p/'whole-parent-comparison.json').write_text(json.dumps(result,indent=2)+'\n')

