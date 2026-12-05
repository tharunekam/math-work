"""Combine full-range source ledgers and check an independent pre-existing set of 91773 canonical extendible masks."""
import argparse,collections,hashlib,json,lzma
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def blocks(raw,w):
 assert len(raw)%w==0
 return [raw[j:j+w] for j in range(0,len(raw),w)]
def main():
 p=argparse.ArgumentParser();p.add_argument('root',type=Path);p.add_argument('out',type=Path);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
 groups=collections.defaultdict(list)
 for f in a.root.rglob('receipt.json'):
  m=json.loads(f.read_bytes());groups[m['cohort']].append((m,f.parent,sha(f.read_bytes())))
 if set(groups)!={'unique335','independent405'}:raise ValueError('missing cohort')
 report={};classify_edges={};indlabels=[]
 def read(meta,path,name):
  z=(path/(name+'.xz')).read_bytes();s=meta['files'][name+'.xz'];assert sha(z)==s['compressed_sha256'] and len(z)==s['bytes'];b=lzma.decompress(z);assert sha(b)==s['raw_sha256'];return b
 for cohort,n in [('unique335',958),('independent405',2028)]:
  g=sorted(groups[cohort],key=lambda rec:rec[0]['first']);assert len(g)==32;ix=0;holes=[];labels=0;nodes=0;source_refs=[];parts=[]
  for meta,path,receipt_hash in g:
   assert meta['first']==ix< meta['stop'];ix=meta['stop'];holes+=meta['unresolved'];nodes+=meta['nodes'];labels+=meta['labelled'];source_refs.append({'first':meta['first'],'stop':ix,'receipt_sha256':receipt_hash,'files':meta['files']})
   if cohort=='unique335':
    assert meta['schema']=='w67-unique335-positive-table-v1'
    row=[json.loads(l) for l in read(meta,path,'rows.jsonl').splitlines()];assert [x['row'] for x in row]==list(range(meta['first'],ix));assert [x['row'] for x in row if not x['complete']]==meta['unresolved']
    selected=read(meta,path,'labels');cl=blocks(read(meta,path,'out.classes'),85);maps=read(meta,path,'out.maps');org=read(meta,path,'out.origins');sat=blocks(read(meta,path,'out.saturated'),85);ext=blocks(read(meta,path,'out.extendible'),85)
    assert len(selected)==17*meta['labelled'] and len(maps)==21*meta['labelled'] and len(org)==35*len(cl)
    assert len(ext)==meta['local_extendible'] and len(sat)==meta['local_saturated'] and len(cl)==len(sat)+len(ext) and set(sat).isdisjoint(ext) and set(cl)==set(sat).union(ext)
    # A unique 335-edge deletion belongs to one historical parent class. A
    # duplicate canonical child from disjoint parent ranges would refute this.
    for k,items in [(True,sat),(False,ext)]:
     for b in items:assert b not in classify_edges;classify_edges[b]=k
    parts.append((meta['first'],meta['stop'],cl))
   else:
    assert meta['schema']=='w67-independent-unique405-set-replay-v1'
    row=[list(map(int,l.split())) for l in read(meta,path,'rows.tsv').splitlines()];assert [r[0] for r in row]==list(range(meta['first'],ix));assert [r[0] for r in row if r[3]]==meta['unresolved']
    data=blocks(read(meta,path,'labels'),19);assert len(data)==sum(r[2] for r in row)==meta['labelled'];indlabels+=data
  assert ix==n
  out={'source_count':n,'complete':not holes,'unresolved':holes,'nodes':nodes,'positive_labels':labels,'source_shards':source_refs};report[cohort]=out
  if cohort=='unique335' and not holes:
   ext=sorted(m for m,s in classify_edges.items() if not s);sat=sorted(m for m,s in classify_edges.items() if s);assert len(ext)==91773
   assert sha(b''.join(ext))=='8e197d6823ce4c56ca21b5db3ff27ae755f29662ded17bc8087426f6bc3c0099'
   roster=sorted(classify_edges);ordinal={b:i for i,b in enumerate(roster)};table=b''.join(roster);(a.out/'unique335.bin.xz').write_bytes(lzma.compress(table,preset=5));(a.out/'unique335-saturated.bin.xz').write_bytes(lzma.compress(b''.join(sat),preset=5))
   maps={str(start):[ordinal[b] for b in masks] for start,stop,masks in parts};(a.out/'unique335-local-to-global.json.xz').write_bytes(lzma.compress(json.dumps(maps,separators=(',',':')).encode()))
   out.update({'canonical_classes':len(roster),'canonical_classes_sha256':sha(table),'saturated':len(sat),'saturated_raw_sha256':sha(b''.join(sat)),'extendible':len(ext),'independent_extendible_classes_sha256':sha(b''.join(ext))})
  if cohort=='independent405' and not holes:
   assert len(indlabels)==len(set(indlabels))==211339
   b=b''.join(sorted(indlabels));assert sha(b)=='ee208c24e768ee27150d332dcbc8e10fa8be5791376bb11a6a07d4f8e57ceac2';out['sorted_positive_set_sha256']=sha(b)
 report['schema']='w67-order17-18-positive-classification-replays-v1';(a.out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:{f:z for f,z in v.items() if f!='source_shards'} for k,v in report.items() if isinstance(v,dict)}));return any(not report[k]['complete'] for k in groups)
if __name__=='__main__':raise SystemExit(main())
