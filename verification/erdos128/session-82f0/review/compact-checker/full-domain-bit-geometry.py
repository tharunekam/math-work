"""Exact reversible geometry-only bit/Rice codec for the full D1 tree.

Weights are deliberately omitted from this sizing experiment. A complete proof
needs either original weights or exact basis reconstruction plus CheckTree.
No Lean decoder or kernel runtime is asserted. Generic fixed-width and Rice
readers are ordinary pure arithmetic; no general decompressor is required.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm,ceil
import hashlib,json
HERE=Path(__file__).resolve().parent;OWNED=HERE.parents[1];REPO=OWNED.parents[2]
PIN='41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'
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
 raw=(OWNED/'search/full-2-5/full-2-5-compressed.json').read_bytes();assert sha(raw)==PIN;packet=json.loads(raw)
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
 sections={n:Bits() for n in ['header','duals','mask_pivots','half_descriptors','split_dictionary','tree','leaf_counts','product_indices','half_indices','square_normals']}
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
 # Worst case: all1694 vertices need a fresh91-bit zero-equation mask.
 basis_bits=91*nl;basis_bytes=ceil(basis_bits/8)
 geometry_bytes=len(raw_sections);generic=70487
 basis_dictionary_example=None
 import gzip
 basis_path=OWNED/'review/basis-weight-all-leaves.json'
 basis_raw=basis_path.read_bytes() if basis_path.exists() else gzip.decompress(basis_path.with_suffix('.json.gz').read_bytes())
 assert sha(basis_raw)=='35bfda0ca1915c50cdcf017c11882a53417f708532193cb5209d8738fb13feac'
 basis_report=json.loads(basis_raw)
 selected=[x for x in basis_report['leaves'] if x['basis_descriptor_varint_bytes']<x['old_common_integer_weight_varint_bytes']]
 basis_dictionary_example={'selected_basis_leaves':len(selected),'distinct_zero_masks':len({x['descriptor']['zero_coefficient_bitmask'] for x in selected})}
 combined=geometry_bytes+basis_bytes
 report={'status':'EXACT_GEOMETRY_ROUNDTRIP_ONLY_WEIGHTS_OMITTED','packet_sha256':PIN,'original_and_decoded_nonweight_tree_sha256':sha(canon(original)),'all_geometry_duals_and_branch_order_roundtrip_exact':True,'zero_weight_products_retained':True,'section_bits':{k:v.total for k,v in sections.items()},'section_bytes':{k:len(v.finish()) for k,v in sections.items()},'geometry_bitstream_sha256':sha(raw_sections),'geometry_bytes':geometry_bytes,'rice_parameters':{'dual_denominator_minus_one':kd,'dual_term_count_minus_one':kt,'dual_row_gaps':ki,'dual_signed_coefficients':kc,'square_signed_coefficients':sqk},'widths':widths,'all_basis_assumption':{'every_leaf_has_a_unique_nonnegative_feasible_weight_vertex':False,'condition_pending_root_numerical_conversion':True,'zero_equation_mask_worst_case_bits_per_leaf':91,'mask_payload_bytes':basis_bytes,'existing_basis_dictionary_example':basis_dictionary_example},'conditional_all_basis_geometry_plus_masks_bytes':combined,'conditional_base85_literal_bytes':ceil(combined/4)*5,'generic_source_bytes':generic,'conditional_base85_plus_generic_bytes':ceil(combined/4)*5+generic,'remaining_source_budget_for_decoder_solver_and_final_application':524288-ceil(combined/4)*5-generic,'upstream_cap_bytes':524288,'general_compressor_needed_for_this_encoding':False,'pure_lean_decoder_implemented':False,'kernel_gaussian_runtime_tested':False,'complete_full_certificate_encoded':False,'lean_acceptance':False}
 p=HERE/'full-domain-bit-geometry-report.json';p.write_bytes((json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
 print(json.dumps(report,sort_keys=True,indent=2));print('REPORT_SHA256',sha(p.read_bytes()),'SCRIPT_SHA256',sha(Path(__file__).read_bytes()))
if __name__=='__main__':main()
