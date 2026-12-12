"""Canonical full D1 vertex geometry/basis encoder for the pure Lean decoder.

Every leaf is bound to the exact unique-vertex report. Original weights are
reconstructed from its zero-equation mask; the final CheckTree proof remains
mandatory. Python geometry and base85 round trips are exact. This generator
does not claim Lean decoder, reconstruction, or theorem acceptance.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm,ceil
import hashlib,json
HERE=Path(__file__).resolve().parent;OWNED=HERE.parents[1];REPO=OWNED.parents[2]
PIN='c8e077ab4a307349f6fe6da8dc02903334de969418cebc823b5cbe8bfd4df9c2'
BASELINE_PIN='41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'
VERTEX_REPORT_PIN='74e6234ea175921594bffc3e2ddf775683f504998ccc3e9e88cb689c0b7bdf4a'
sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda x:json.dumps(x,separators=(',',':')).encode()
zig=lambda n:2*n if n>=0 else -2*n-1
unzig=lambda n:n//2 if n%2==0 else -(n//2)-1
ricebits=lambda n,k:(n>>k)+1+k
choose=lambda values:min(range(8),key=lambda k:sum(ricebits(x,k) for x in values))
class Bits:
 def __init__(self):self.out=bytearray();self.pending=0;self.count=0;self.total=0
 def put(self,x,n):
  assert 0<=x<1<<n if n else x==0
  self.pending|=x<<self.count;self.count+=n;self.total+=n
  while self.count>=8:self.out.append(self.pending&255);self.pending>>=8;self.count-=8
 def rice(self,x,k):
  q=x>>k
  self.put(0,q);self.put(1,1);self.put(x&((1<<k)-1),k)
 def finish(self):return bytes(self.out)+(bytes([self.pending]) if self.count else b'')
class Read:
 def __init__(self,b,n):self.b=b;self.n=n;self.i=0
 def take(self,n):
  assert self.i+n<=self.n
  v=0
  for k in range(n):v|=((self.b[(self.i+k)//8]>>((self.i+k)%8))&1)<<k
  self.i+=n;return v
 def rice(self,k):
  q=0
  while self.take(1)==0:q+=1
  return (q<<k)|self.take(k)

def main():
 raw=(OWNED/'search/full-2-5/full-2-5-vertices.json').read_bytes();assert sha(raw)==PIN;packet=json.loads(raw)
 report_raw=(OWNED/'review/full-2-5-vertices-report.json').read_bytes();assert sha(report_raw)==VERTEX_REPORT_PIN
 vertex_report=json.loads(report_raw);vertex_by_index={x['leaf_index']:x for x in vertex_report['leaves']}
 assert vertex_report['candidate_packet_sha256']==PIN and vertex_report['source_packet_sha256']==BASELINE_PIN
 assert vertex_report['converted_leaves']==1694 and vertex_report['fallback_leaves']==[]
 baseline_raw=(OWNED/'search/full-2-5/full-2-5-compressed.json').read_bytes();assert sha(baseline_raw)==BASELINE_PIN
 baseline=json.loads(baseline_raw)
 from collections import Counter
 def check_subset(old,new):
  assert old[0]==new[0]
  if old[0]=='b':
   assert old[1:3]==new[1:3];check_subset(old[3],new[3]);check_subset(old[4],new[4]);return
  p,h,s=old[1];pp,hh,ss=new[1]
  for before,after in [(Counter((i,j) for i,j,q in p),Counter((i,j) for i,j,q in pp)),(Counter(tuple(a) for a,q in s),Counter(tuple(a) for a,q in ss)),(Counter(canon([m,v,lo,hi]) for m,v,q,lo,hi in h),Counter(canon([m,v,lo,hi]) for m,v,q,lo,hi in hh))]:
   assert all(n<=before[k] for k,n in after.items())
 check_subset(baseline['tree'],packet['tree'])
 zero_masks=[]
 duals=[];di={};halves=[];hi={};maskpivots=[];mi={};leaves=[];tree=[];splitmasks=[];si={};paths=[]
 def dual(xs):
  key=canon(xs)
  if key not in di:di[key]=len(duals);duals.append(xs)
  return di[key]
 def walk(n,path):
  if n[0]=='b':
   _,a,b,l,r=n;assert b=='1/2' and set(a)<={0,1};mask=sum(x<<j for j,x in enumerate(a))
   if mask not in si:si[mask]=len(splitmasks);splitmasks.append(mask)
   tree.append(si[mask]+1);walk(l,path+[(a,b)]);walk(r,path+[([-x for x in a],'-1/2')])
  else:
   tree.append(0);p,h,s=n[1];hh=[]
   row=vertex_by_index[len(leaves)]
   assert row['candidate_leaf_sha256']==sha(canon(n)) and row['signed_path_sha256']==sha(canon(path))
   assert row['status']=='unique_exact_vertex' and row['free_variables']==0 and row['rank']==len(p)+len(h)+len(s)
   zero_masks.append(int(row['zero_coefficient_bitmask']))
   for mask,pivot,q,lo,high in h:
    mp=(mask,pivot)
    if mp not in mi:mi[mp]=len(maskpivots);maskpivots.append(mp)
    desc=(mi[mp],dual(lo),dual(high))
    if desc not in hi:hi[desc]=len(halves);halves.append(desc)
    hh.append(hi[desc])
   leaves.append({'products':[(i,j) for i,j,q in p],'halves':hh,'squares':[a for a,q in s],'depth':len(path)})
   paths.append(path)
 walk(packet['tree'],[])
 scaled_duals=[];dnums=[];tnums=[];inums=[];cnums=[]
 for xs in duals:
  d=lcm(*(F(q).denominator for i,q in xs));terms=[(i,int(F(q)*d)) for i,q in xs];scaled_duals.append((d,terms));dnums.append(d-1);tnums.append(len(xs)-1);last=0
  for i,q in terms:inums.append(i-last);last=i;cnums.append(zig(q))
 kd,kt,ki,kc=map(choose,[dnums,tnums,inums,cnums])
 sqk=min(range(4),key=lambda k:sum(min(54,sum(ricebits(zig(x),k) for x in a)) for leaf in leaves for a in leaf['squares']))
 sections={n:Bits() for n in ['header','duals','mask_pivots','half_descriptors','split_dictionary','tree','leaf_counts','product_indices','half_indices','square_normals','zero_masks']}
 bw=lambda n:max(1,(n-1).bit_length())
 widths={'dual':bw(len(duals)),'mask_pivot':bw(len(maskpivots)),'half':bw(len(halves)),'split':bw(len(splitmasks)),'product_count':bw(1+max(len(x['products']) for x in leaves)),'half_count':bw(1+max(len(x['halves']) for x in leaves)),'square_count':bw(1+max(len(x['squares']) for x in leaves))}
 for v in [len(duals),len(maskpivots),len(halves),len(splitmasks),len(tree),len(leaves)]:sections['header'].put(v,16)
 for v in [kd,kt,ki,kc,sqk]:sections['header'].put(v,3)
 for name in widths:sections['header'].put(widths[name],4)
 for d,terms in scaled_duals:
  b=sections['duals'];b.rice(d-1,kd);b.rice(len(terms)-1,kt);last=0
  for i,q in terms:b.rice(i-last,ki);last=i;b.rice(zig(q),kc)
 for mask,pivot in maskpivots:sections['mask_pivots'].put(mask,13);sections['mask_pivots'].put(pivot,4)
 for mp,lo,high in halves:
  b=sections['half_descriptors'];b.put(mp,widths['mask_pivot']);b.put(lo,widths['dual']);b.put(high,widths['dual'])
 for mask in splitmasks:sections['split_dictionary'].put(mask,13)
 for v in tree:
  b=sections['tree'];b.put(int(v!=0),1)
  if v:b.put(v-1,widths['split'])
 for leaf in leaves:
  np,nh,ns=map(len,[leaf['products'],leaf['halves'],leaf['squares']]);b=sections['leaf_counts']
  for name,n in [('product_count',np),('half_count',nh),('square_count',ns)]:b.put(n,widths[name])
  n=34+leaf['depth'];last=0;gaps=[]
  for i,j in leaf['products']:
   rank=i*n-i*(i-1)//2+j-i;gaps.append(rank-last);last=rank
  k=choose(gaps);b=sections['product_indices'];b.put(k,3)
  for x in gaps:b.rice(x,k)
  for h in leaf['halves']:sections['half_indices'].put(h,widths['half'])
  for a in leaf['squares']:
   assert len(a)==13 and all(-8<=x<=8 for x in a);b=sections['square_normals'];use_rice=sum(ricebits(zig(x),sqk) for x in a)<54;b.put(int(use_rice),1)
   if use_rice:
    for x in a:b.rice(zig(x),sqk)
   else:b.put(sum((x+8)*17**j for j,x in enumerate(a)),54)
 for mask in zero_masks:sections['zero_masks'].put(mask,91)
 # Independently decode every section, reconstructing the full original nonweight tree.
 rr={k:Read(v.finish(),v.total) for k,v in sections.items()}
 hd=rr['header'];nd,nmp,nh,ns,nt,nl=[hd.take(16) for _ in range(6)];dk,tk,ik,ck,qk=[hd.take(3) for _ in range(5)];ww={k:hd.take(4) for k in widths}
 out_duals=[]
 for _ in range(nd):
  r=rr['duals'];d=r.rice(dk)+1;count=r.rice(tk)+1;xs=[];i=0
  for _ in range(count):i+=r.rice(ik);xs.append([i,str(F(unzig(r.rice(ck)),d))])
  out_duals.append(xs)
 assert out_duals==duals
 out_mps=[(rr['mask_pivots'].take(13),rr['mask_pivots'].take(4)) for _ in range(nmp)]
 out_h=[tuple(rr['half_descriptors'].take(ww[k]) for k in ['mask_pivot','dual','dual']) for _ in range(nh)]
 out_split=[rr['split_dictionary'].take(13) for _ in range(ns)]
 out_tree=[]
 for _ in range(nt):out_tree.append(rr['tree'].take(ww['split'])+1 if rr['tree'].take(1) else 0)
 out_leaves=[]
 for index in range(nl):
  np,nh,ns=[rr['leaf_counts'].take(ww[k]) for k in ['product_count','half_count','square_count']];n=34+len(paths[index]);r=rr['product_indices'];k=r.take(3);rank=0;products=[]
  for _ in range(np):
   rank+=r.rice(k);i=0;j=rank
   while j>=n-i:j-=n-i;i+=1
   products.append([i,i+j])
  h=[]
  for _ in range(nh):
   mp,lo,high=out_h[rr['half_indices'].take(ww['half'])];mask,pivot=out_mps[mp];h.append([mask,pivot,out_duals[lo],out_duals[high]])
  squares=[]
  for _ in range(ns):
   r=rr['square_normals']
   if r.take(1):a=[unzig(r.rice(qk)) for _ in range(13)]
   else:
    v=r.take(54);a=[]
    for _ in range(13):a.append(v%17-8);v//=17
    assert v==0
   squares.append(a)
  out_leaves.append(['q',[products,h,squares]])
 recovered_zero_masks=[rr['zero_masks'].take(91) for _ in range(nl)]
 assert recovered_zero_masks==zero_masks
 assert all(r.i==r.n for r in rr.values())
 def strip(n):
  if n[0]=='b':return ['b',n[1],n[2],strip(n[3]),strip(n[4])]
  p,h,s=n[1];return ['q',[[[i,j] for i,j,q in p],[[m,v,lo,high] for m,v,q,lo,high in h],[a for a,q in s]]]
 cursor=[0,0]
 def rebuild():
  v=out_tree[cursor[0]];cursor[0]+=1
  if not v:leaf=out_leaves[cursor[1]];cursor[1]+=1;return leaf
  mask=out_split[v-1];l=rebuild();r=rebuild();return ['b',[(mask>>j)&1 for j in range(13)],'1/2',l,r]
 decoded=rebuild();original=strip(packet['tree']);assert decoded==original and cursor==[nt,nl]
 raw_sections=b''.join(v.finish() for v in sections.values())
 # Bind the complete decoder frame and an escape-free ASCII85 Lean literal.
 body=raw_sections;frame=b'E128'+len(body).to_bytes(4,'little')+body
 alphabet=''.join(chr(i) for i in range(33,120) if i not in (34,92));assert len(alphabet)==85
 padded=frame+b'\0'*((-len(frame))%4);chars=[]
 for i in range(0,len(padded),4):
  value=int.from_bytes(padded[i:i+4],'big');block=[]
  for _ in range(5):block.append(alphabet[value%85]);value//=85
  assert value==0;chars.extend(reversed(block))
 payload=''.join(chars);decoded_frame=bytearray()
 for i in range(0,len(payload),5):
  value=0
  for c in payload[i:i+5]:value=85*value+alphabet.index(c)
  assert value<2**32;decoded_frame.extend(value.to_bytes(4,'big'))
 assert bytes(decoded_frame[:len(frame)])==frame
 assert bytes(decoded_frame[:4])==b'E128' and int.from_bytes(decoded_frame[4:8],'little')==len(body)
 lean=('import E128Session82f0.Compact.Encoding\nimport E128Session82f0.Compact.Domain\n\n'
       '/- Exact full2/5 vertex packet encoded as ordinary data. Uncompiled; a separate CheckTree proof is mandatory. -/\n'
       'set_option autoImplicit false\nnamespace E128Session82f0.Compact.PackedData\n'
       'def encodedPayload : String := "'+payload+'"\n'
       'def fullTree : ProofTree 21 := Encoding.decodeTree d1BaseSystem d1Graph encodedPayload\n'
       'end E128Session82f0.Compact.PackedData\n')
 (HERE/'full-domain-vertices.bin').write_bytes(frame)
 (HERE/'full-domain-EncodedData.lean').write_bytes(lean.encode())
 dependencies=[REPO/'lemmas/E128Session82f0/Compact'/f'{n}.lean' for n in ['Algebra','Capacity','Half','Certificate','Tree','Domain','ReconstructArithmetic','Reconstruct','Encoding']]
 dependencies +=[REPO/'lemmas/E128Session82f0/CompactSelection.lean',OWNED/'inputs/VegaDonors.lean']
 dependencies +=[OWNED/'inputs/inputs'/f'{n}.lean' for n in ['Interpolation','W160Mask','SupportLift']]
 dep_rows=[{'path':str(p.relative_to(REPO)),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())} for p in dependencies]
 report={'status':'EXACT_ALL_VERTEX_GEOMETRY_AND_BASIS_FRAME_GENERATED_NOT_LEAN_ACCEPTED','packet_sha256':PIN,'baseline_packet_sha256':BASELINE_PIN,'vertex_report_sha256':VERTEX_REPORT_PIN,'original_and_decoded_nonweight_tree_sha256':sha(canon(original)),'all_geometry_duals_branches_and_basis_masks_roundtrip_exact':True,'all_candidate_columns_are_original_column_subsets':True,'retained_capacity_duals_byte_semantics_unchanged':True,'all_leaf_and_signed_path_hashes_match_unique_vertex_report':True,'every_leaf_report_has_zero_free_variables_and_full_column_rank':True,'new_global_assumptions':0,'section_bits':{k:v.total for k,v in sections.items()},'section_bytes':{k:len(v.finish()) for k,v in sections.items()},'frame_bytes':len(frame),'frame_sha256':sha(frame),'base85_literal_bytes':len(payload),'encoded_data_module_bytes':len(lean.encode()),'encoded_data_module_sha256':sha(lean.encode()),'dependencies':dep_rows,'dependency_source_bytes':sum(x['bytes'] for x in dep_rows),'complete_dependency_and_data_bytes_before_import_deduplication':sum(x['bytes'] for x in dep_rows)+len(lean.encode()),'remaining_cap_bytes_before_final_CheckTree_and_donor_application':524288-sum(x['bytes'] for x in dep_rows)-len(lean.encode()),'upstream_cap_bytes':524288,'generic_lean_decoder_written_but_not_compiled':True,'gaussian_weights_not_recomputed_by_this_generator':True,'kernel_runtime_tested':False,'lean_acceptance':False,'script_sha256':sha(Path(__file__).read_bytes())}
 out=HERE/'full-domain-encoding-manifest.json';out.write_bytes((json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
 print(json.dumps({k:v for k,v in report.items() if k not in ['dependencies','section_bits','section_bytes']},sort_keys=True,indent=2));print('MANIFEST_SHA256',sha(out.read_bytes()))
if __name__=='__main__':main()
