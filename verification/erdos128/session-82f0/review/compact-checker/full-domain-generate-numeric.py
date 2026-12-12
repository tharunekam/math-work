"""Canonical full D1 vertex geometry/basis encoder for the pure Lean decoder.

Every leaf is bound to the exact unique-vertex report. Original weights are
reconstructed from its zero-equation mask; the final CheckTree proof remains
mandatory. Python geometry and base85 round trips are exact. This generator
does not claim Lean decoder, reconstruction, or theorem acceptance.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm,ceil,comb
from collections import Counter
import heapq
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

def huffman_lengths(values):
 c=Counter(values);heap=[(v,i,k) for i,(k,v) in enumerate(sorted(c.items()))];heapq.heapify(heap);serial=len(heap)
 while len(heap)>1:
  a,_,x=heapq.heappop(heap);b,_,y=heapq.heappop(heap);heapq.heappush(heap,(a+b,serial,(x,y)));serial+=1
 out={}
 def walk(t,n):
  if isinstance(t,int):out[t]=max(n,1)
  else:walk(t[0],n+1);walk(t[1],n+1)
 walk(heap[0][2],0);return out

def huffman_codes(lengths):
 code=0;previous=0;out={}
 for symbol,length in sorted(lengths.items(),key=lambda kv:(kv[1],kv[0])):
  code<<=length-previous;out[symbol]=(code,length);code+=1;previous=length
 return out

def hwrite(writer,codes,value):
 code,length=codes[value]
 for j in reversed(range(length)):writer.put((code>>j)&1,1)

def hread(reader,codes):
 lookup={(code,length):value for value,(code,length) in codes.items()};code=0
 for length in range(1,1+max(n for _,n in codes.values())):
  code=2*code+reader.take(1)
  if (code,length) in lookup:return lookup[(code,length)]
 raise AssertionError('Invalid Huffman prefix')

def small_mask_encoding(mask):
 ones=[i for i in range(91) if mask>>i&1]
 complement=len(ones)>45
 positions=[i for i in range(91) if not mask>>i&1] if complement else ones
 k=len(positions);rank=sum(comb(v,j) for j,v in enumerate(positions,1))
 assert k<=45 and rank<comb(91,k)
 return int(complement),k,rank,(comb(91,k)-1).bit_length()

def small_mask_decode(complement,k,rank):
 assert k<=45 and rank<comb(91,k)
 positions=[];bound=91
 for j in reversed(range(1,k+1)):
  v=max(i for i in range(j-1,bound) if comb(i,j)<=rank);positions.append(v);rank-=comb(v,j);bound=v
 assert rank==0
 mask=sum(1<<v for v in positions)
 return ((1<<91)-1)-mask if complement else mask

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
 all_gaps=[];all_coeffs=[]
 for leaf in leaves:
  n=34+leaf['depth'];last=0
  for i,j in leaf['products']:
   rank=i*n-i*(i-1)//2+j-i;all_gaps.append(rank-last);last=rank
  all_coeffs.extend(zig(x) for a in leaf['squares'] for x in a)
 product_lengths=huffman_lengths(all_gaps);square_lengths=huffman_lengths(all_coeffs)
 product_codes=huffman_codes(product_lengths);square_codes=huffman_codes(square_lengths)
 max_product_symbol=max(product_lengths)
 assert max(product_lengths.values())<32 and max(square_lengths.values())<8
 scaled_duals=[];dnums=[];tnums=[];inums=[];cnums=[]
 for xs in duals:
  d=lcm(*(F(q).denominator for i,q in xs));terms=[(i,int(F(q)*d)) for i,q in xs];scaled_duals.append((d,terms));dnums.append(d-1);tnums.append(len(xs)-1);last=0
  for i,q in terms:inums.append(i-last);last=i;cnums.append(zig(q))
 kd,kt,ki,kc=map(choose,[dnums,tnums,inums,cnums])
 sqk=min(range(4),key=lambda k:sum(min(54,sum(ricebits(zig(x),k) for x in a)) for leaf in leaves for a in leaf['squares']))
 sections={n:Bits() for n in ['header','product_codebook','square_codebook','duals','mask_pivots','half_descriptors','split_dictionary','tree','leaf_counts','product_indices','half_indices','square_normals','zero_masks']}
 bw=lambda n:max(1,(n-1).bit_length())
 widths={'dual':bw(len(duals)),'mask_pivot':bw(len(maskpivots)),'half':bw(len(halves)),'split':bw(len(splitmasks)),'product_count':bw(1+max(len(x['products']) for x in leaves)),'half_count':bw(1+max(len(x['halves']) for x in leaves)),'square_count':bw(1+max(len(x['squares']) for x in leaves))}
 for v in [len(duals),len(maskpivots),len(halves),len(splitmasks),len(tree),len(leaves)]:sections['header'].put(v,16)
 for v in [kd,kt,ki,kc]:sections['header'].put(v,3)
 for name in widths:sections['header'].put(widths[name],4)
 sections['header'].put(max_product_symbol,16)
 for i in range(max_product_symbol+1):sections['product_codebook'].put(product_lengths.get(i,0),5)
 for i in range(17):sections['square_codebook'].put(square_lengths.get(i,0),3)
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
 next_half=0
 for leaf in leaves:
  np,nh,ns=map(len,[leaf['products'],leaf['halves'],leaf['squares']]);b=sections['leaf_counts']
  for name,n in [('product_count',np),('half_count',nh),('square_count',ns)]:b.put(n,widths[name])
  n=34+leaf['depth'];last=0;gaps=[]
  for i,j in leaf['products']:
   rank=i*n-i*(i-1)//2+j-i;gaps.append(rank-last);last=rank
  for x in gaps:hwrite(sections['product_indices'],product_codes,x)
  events=[];recency=[]
  for h in leaf['halves']:
   if h==next_half:events.append((0,0));next_half+=1
   else:
    assert h<next_half;distance=next_half-1-h;events.append((1,distance));recency.append(distance)
  costs=[sum(ricebits(x,k) for x in recency) for k in range(14)]+[widths['half']*len(recency)]
  mode=min(range(15),key=lambda k:costs[k]);b=sections['half_indices'];b.put(mode,4)
  for tag,distance in events:
   b.put(tag,1)
   if tag:
    if mode==14:b.put(distance,widths['half'])
    else:b.rice(distance,mode)
  for a in leaf['squares']:
   for x in a:hwrite(sections['square_normals'],square_codes,zig(x))
 assert next_half==len(halves)
 for mask in zero_masks:
  flag,k,rank,width=small_mask_encoding(mask);b=sections['zero_masks'];b.put(flag,1);b.put(k,6);b.put(rank,width)
 # Independently decode every section, reconstructing the full original nonweight tree.
 rr={k:Read(v.finish(),v.total) for k,v in sections.items()}
 hd=rr['header'];nd,nmp,nh,ns,nt,nl=[hd.take(16) for _ in range(6)];dk,tk,ik,ck=[hd.take(3) for _ in range(4)];ww={k:hd.take(4) for k in widths};max_symbol=hd.take(16)
 read_pl={i:rr['product_codebook'].take(5) for i in range(max_symbol+1)};read_ql={i:rr['square_codebook'].take(3) for i in range(17)}
 read_pc=huffman_codes({k:v for k,v in read_pl.items() if v});read_qc=huffman_codes({k:v for k,v in read_ql.items() if v})
 assert read_pc==product_codes and read_qc==square_codes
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
 out_leaves=[];next_half=0
 for index in range(nl):
  np,nh,ns=[rr['leaf_counts'].take(ww[k]) for k in ['product_count','half_count','square_count']];n=34+len(paths[index]);r=rr['product_indices'];rank=0;products=[]
  for _ in range(np):
   rank+=hread(r,read_pc);i=0;j=rank
   while j>=n-i:j-=n-i;i+=1
   products.append([i,i+j])
  h=[];r=rr['half_indices'];mode=r.take(4);assert mode<=14
  for _ in range(nh):
   if r.take(1):
    distance=r.take(ww['half']) if mode==14 else r.rice(mode);assert distance<next_half;index_h=next_half-1-distance
   else:index_h=next_half;next_half+=1
   mp,lo,high=out_h[index_h];mask,pivot=out_mps[mp];h.append([mask,pivot,out_duals[lo],out_duals[high]])
  squares=[]
  for _ in range(ns):squares.append([unzig(hread(rr['square_normals'],read_qc)) for _ in range(13)])
  out_leaves.append(['q',[products,h,squares]])
 recovered_zero_masks=[]
 for _ in range(nl):
  r=rr['zero_masks'];flag=r.take(1);k=r.take(6);rank=r.take((comb(91,k)-1).bit_length());recovered_zero_masks.append(small_mask_decode(flag,k,rank))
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
 # Numeric-only frame: no string/name/custom-syntax representation is used.
 body=raw_sections;frame=b'E12N'+len(body).to_bytes(4,'little')+body
 blocks=[int.from_bytes(frame[i:i+4096],'little') for i in range(0,len(frame),4096)]
 restored=b''.join(n.to_bytes(min(4096,len(frame)-4096*i),'little') for i,n in enumerate(blocks))
 assert restored==frame
 literals=['0x'+format(n,'x') for n in blocks]
 lean=('import E128Session82f0.Compact.NumericEncoding\nimport E128Session82f0.Compact.Domain\n\n'
       '/- Numeric data for the exact full donor candidate; CheckTree remains mandatory. -/\n'
       'set_option autoImplicit false\nnamespace E128Session82f0.Compact.NumericData\n'
       'def payloadLength : Nat := '+str(len(frame))+'\n'
       'def payloadBlocks : Array Nat := #[\n'+',\n'.join(literals)+']\n'
       'def fullTree : ProofTree 21 := NumericEncoding.decodeTree d1BaseSystem d1Graph payloadLength payloadBlocks\n'
       'end E128Session82f0.Compact.NumericData\n')
 assert chr(34) not in lean
 (HERE/'full-domain-numeric-v2.bin').write_bytes(frame)
 (HERE/'full-domain-NumericData.lean').write_bytes(lean.encode())
 report={'status':'NUMERIC_V2_COMPLETE_GEOMETRY_BASIS_ROUNDTRIP_NOT_LEAN_ACCEPTED','packet_sha256':PIN,'baseline_packet_sha256':BASELINE_PIN,'vertex_report_sha256':VERTEX_REPORT_PIN,'original_and_decoded_nonweight_tree_sha256':sha(canon(original)),'all_geometry_duals_branches_basis_masks_and_numeric_frame_roundtrip_exact':True,'all_candidate_columns_are_original_column_subsets':True,'retained_capacity_duals_unchanged':True,'all_leaf_and_signed_path_hashes_match_unique_vertex_report':True,'every_leaf_report_has_zero_free_variables_and_full_column_rank':True,'new_global_assumptions':0,'section_bits':{k:v.total for k,v in sections.items()},'section_bytes':{k:len(v.finish()) for k,v in sections.items()},'frame_bytes':len(frame),'frame_sha256':sha(frame),'nat_block_bytes':4096,'nat_blocks':len(blocks),'numeric_data_module_bytes':len(lean.encode()),'numeric_data_module_sha256':sha(lean.encode()),'double_quote_characters':lean.count(chr(34)),'no_general_decompressor':True,'kernel_runtime_tested':False,'lean_acceptance':False,'script_sha256':sha(Path(__file__).read_bytes())}
 out=HERE/'full-domain-numeric-v2-manifest.json';out.write_bytes((json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
 print(json.dumps(report,sort_keys=True,indent=2));print('MANIFEST_SHA256',sha(out.read_bytes()))
if __name__=='__main__':main()
