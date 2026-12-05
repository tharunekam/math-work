"""Identify the exact half-mass assumptions at every complete Lean module subtree."""
import argparse,hashlib,json
from pathlib import Path
from compile_hosted_cell import IndexedNodes,digest

def extract(src,manifest_file,output):
    tree=IndexedNodes(src);meta=tree.metadata;manifest=json.loads(manifest_file.read_bytes());m=meta['cell'];assert not meta['pending'] and manifest['namespace']==f'W113Vega13.C{m:02}';paths={};i=0
    def visit(path,steps):
        nonlocal i
        root=i;i+=1;paths[root]=(path,steps)
        if path in tree.splits:
            mask=tree.splits[path]['mask'];assert type(mask) is int and 0<mask<8191
            visit(path+'1',steps+[[mask,True]]);visit(path+'0',steps+[[mask,False]])
    visit('',[]);assert i==len(tree);blocks={}
    for name,info in manifest['modules'].items():
        path,checks=paths[info['subtree']];leaves=info['leaves'];assert all(paths[j][0].startswith(path) and paths[j][0] not in tree.splits for j in leaves);blocks[name]={'subtree_root':info['subtree'],'path':path,'half_mass_comparisons':checks,'leaves':len(leaves),'leaf_source_bytes':info['bytes']}
    prefixes={b['path'] for b in blocks.values()};assert sum(x['leaves'] for x in blocks.values())==manifest['leaves']
    for path in tree:
        if path not in tree.splits:assert sum(path[:k] in prefixes for k in range(len(path)+1))==1
    tree.close();result={'cell':m,'input_sha256':digest(src),'units':'true means 2 times the total weight of the mask is at least the total; false means strictly less; the certificate proves the closure','partition':blocks};output.write_text(json.dumps(result,separators=(',',':'))+'\n');print(len(blocks),max(len(z['path']) for z in blocks.values()),sum(z['leaves'] for z in blocks.values()),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('packet',type=Path);ap.add_argument('module_manifest',type=Path);ap.add_argument('output',type=Path);v=ap.parse_args();extract(v.packet,v.module_manifest,v.output)
