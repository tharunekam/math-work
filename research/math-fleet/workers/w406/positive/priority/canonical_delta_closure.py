"""Use exact unchanged reduction arities and a conservative upper bound on newly changed source rows."""
from pathlib import Path
import base64
import functools
import gzip
import hashlib
import json
root=Path(__file__).resolve().parent
previous=json.loads(gzip.decompress((root/'canonical-recursive-47630239946.json.gz').read_bytes()))
observed=json.loads((root/'physical-d69a08928a.json').read_text())
old=previous['matched_physical_files']
current=observed['all_Erdos1052_entries']
kept={p for p,blob in current.items() if p in old and old[p]['blob']==blob}
changed={p:v for p,v in current.items() if p not in kept}
positive=set()
alternatives={}
potential_sibling_changes=[]
for path,blob in current.items():
    folder,name=path.split('/'); ident=name[:-5]
    if folder=='proofs':
        positive.add(ident)
        continue
    target=ident.rsplit('.',1)[0]
    args=old[path]['hypotheses'] if path in kept else [ident+'.H1',ident+'.H2']
    alternatives.setdefault(target,[]).append((ident,args))
@functools.lru_cache(None)
def closed(t):
    return t in positive or any(all(closed(h) for h in hypotheses) for _,hypotheses in alternatives.get(t,[]))
ancestors=observed['original_ancestor_entries']
checks={}
for a in ancestors:
    checks[a]={'direct':('proofs/'+a+'.lean') in current,'upper_bound_closure':closed(a),'alternatives':{}}
    for red,hs in alternatives.get(a,[]):
        checks[a]['alternatives'][red]={'all_possible':all(closed(h) for h in hs),'failed_required':[h for h in hs if not closed(h)]}
tokens=previous['target'].split('.')
for j in range(2,len(tokens),2):
    r='.'.join(tokens[:j+1]); active='.'.join(tokens[:j+2]);k='reductions/'+r+'.lean'
    assert k in kept
    for h in old[k]['hypotheses']:
        if h!=active:
            pf='proofs/'+h+'.lean'
            if pf in changed:potential_sibling_changes.append((pf,changed[pf]))
out={'canonical':observed['canonical'],'observed_utc':observed['checked_at'],'prior':previous['canonical'],
     'algorithm':'Every direct proof is provisionally positive. All unchanged reductions require every originally extracted actual hypothesis. Every changed reduction is treated optimistically as requiring only H1 and H2. Thus a false possible-closure result is a proof of physical nonclosure. True results require exact further inspection.',
     'prior_blobs_reused':len(kept),'new_or_changed_blobs':len(changed),'deleted_blobs':len(set(old)-set(current)),
     'trees':observed['physical_directory_trees'],'family_physical_paths':len(current),'exact_scope':observed['exact_finite43_and_descendants'],
     'ancestor_results':checks,'changed_direct_siblings_on_original_route':potential_sibling_changes,'changed':changed}
(root/'d69a0892-finite43-incremental-closure.json').write_text(json.dumps(out,indent=2)+'\n')
raw=json.dumps(current,sort_keys=True,separators=(',',':')).encode()
compressed=gzip.compress(raw,compresslevel=9,mtime=0)
summary={'canonical':observed['canonical'],'trees':observed['physical_directory_trees'],'physical_entry_counts':observed['full_directory_entry_counts'],
 'family':'Erdos1052.','entries':len(current),'encoding':'gzip+base64','sha256_uncompressed':hashlib.sha256(raw).hexdigest(),'sha256_compressed':hashlib.sha256(compressed).hexdigest(),'paths_to_blobs_gzip_b64':base64.b64encode(compressed).decode()}
(root/'d69a0892-exact-family-index.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
print('ancestor upper bounds',[(k,r['upper_bound_closure']) for k,r in checks.items()],flush=True)
print('changed sibling proofs',potential_sibling_changes,'compressed bytes',len(compressed),flush=True)
