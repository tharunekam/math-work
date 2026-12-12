"""Reversible full D1 data encoding and source-size measurement, not Lean proof.

Original graph/certificates retain W9061604/W160/W17/@AmfixXx/@sanchan credit.
Only new full-domain-* review outputs are written. Canonical packets and Lean
sources are read-only. Compression measurements are not decoder correctness or
kernel-runtime claims. An ordinary total decoder can remain untrusted: the
proved CheckTree/CheckLeaf soundness still checks the resulting certificate.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm, ceil, log2
from collections import Counter
import bz2, gzip, hashlib, json, lzma, time, zlib
HERE=Path(__file__).resolve().parent
OWNED=HERE.parents[1]
REPO=OWNED.parents[2]
PACKET=OWNED/'search/full-2-5/full-2-5-compressed.json'
PIN='41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'
sha=lambda b:hashlib.sha256(b).hexdigest()
canon=lambda x:json.dumps(x,separators=(',',':')).encode()

def uvar(n):
 assert n>=0
 b=bytearray()
 while n>=128:b.append((n&127)|128);n>>=7
 b.append(n);return bytes(b)

def zig(n):return 2*n if n>=0 else -2*n-1

def unzig(n):return n//2 if n%2==0 else -(n//2)-1

class Reader:
 def __init__(self,b):self.b=b;self.i=0
 def nat(self):
  n=shift=0
  while True:
   assert self.i<len(self.b)
   v=self.b[self.i];self.i+=1;n|=(v&127)<<shift
   if v<128:return n
   shift+=7

def compress_sizes(b):
 return {'bytes':len(b),'sha256':sha(b),'gzip9_bytes':len(gzip.compress(b,compresslevel=9,mtime=0)),
         'zlib9_bytes':len(zlib.compress(b,9)),'bzip2_bytes':len(bz2.compress(b,9)),
         'xz_lzma2_bytes':len(lzma.compress(b,preset=6))}

def main():
 started=time.monotonic();raw=PACKET.read_bytes();assert sha(raw)==PIN
 source=json.loads(raw);assert source['alpha']=='2/5' and source['orientation']==[]
 duals=[];dual_ids={};descs=[];desc_ids={};leaves=[];tree=[];depths=[];split_masks=[]
 def intern_dual(xs):
  key=canon(xs)
  if key not in dual_ids:dual_ids[key]=len(duals);duals.append(xs)
  return dual_ids[key]
 def walk(n,depth):
  if n[0]=='b':
   _,a,b,ge,le=n;assert b=='1/2' and len(a)==13 and set(a)<={0,1}
   mask=sum(v<<i for i,v in enumerate(a));tree.append(mask+1);split_masks.append(mask)
   walk(ge,depth+1);walk(le,depth+1)
  else:
   assert n[0]=='q';p,h,s=n[1];tree.append(0);depths.append(depth)
   d=lcm(*[F(x[2]).denominator for x in p+h],*[F(x[1]).denominator for x in s])
   pp=[[i*65+j,int(F(q)*d)] for i,j,q in p]
   assert all(0<=i<=j<34+depth for i,j,q in p)
   assert all(pp[i][0]<pp[i+1][0] for i in range(len(pp)-1))
   hh=[]
   for mask,pivot,q,lo,hi in h:
    desc=(mask*13+pivot,intern_dual(lo),intern_dual(hi))
    if desc not in desc_ids:desc_ids[desc]=len(descs);descs.append(desc)
    hh.append([desc_ids[desc],int(F(q)*d)])
   ss=[]
   for a,q in s:
    assert len(a)==13 and all(-8<=x<=8 for x in a)
    v=sum((x+8)*17**i for i,x in enumerate(a));ss.append([v,int(F(q)*d)])
   assert all(q>=0 for _,q in pp+ss) and all(q>0 for _,q in hh)
   assert sum(q for _,q in hh)==d
   leaves.append([d,pp,hh,ss])
 walk(source['tree'],0)
 assert len(leaves)==1694 and len(tree)==3387
 sections={n:bytearray() for n in ['header','dual_dictionary','half_dictionary','tree','leaf_counts_denominators','product_indices','product_weights','half_indices','half_weights','square_normals','square_weights']}
 sections['header'].extend(b'D1C1')
 for n in [len(duals),len(descs),len(tree),len(leaves)]:sections['header'].extend(uvar(n))
 for xs in duals:
  d=lcm(*(F(q).denominator for i,q in xs));b=sections['dual_dictionary'];b.extend(uvar(d));b.extend(uvar(len(xs)))
  last=0
  for i,q in xs:
   assert i>=last;b.extend(uvar(i-last));last=i;b.extend(uvar(zig(int(F(q)*d))))
 for desc in descs:
  for x in desc:sections['half_dictionary'].extend(uvar(x))
 for x in tree:sections['tree'].extend(uvar(x))
 for d,p,h,s in leaves:
  for x in [d,len(p),len(h),len(s)]:sections['leaf_counts_denominators'].extend(uvar(x))
  last=0
  for k,q in p:sections['product_indices'].extend(uvar(k-last));last=k;sections['product_weights'].extend(uvar(q))
  for k,q in h:sections['half_indices'].extend(uvar(k));sections['half_weights'].extend(uvar(q))
  for k,q in s:sections['square_normals'].extend(uvar(k));sections['square_weights'].extend(uvar(q))
 order=list(sections)
 # Each section length makes the self-contained byte stream easy to decode.
 encoded=b'D1PK'+uvar(len(order))+b''.join(uvar(len(sections[k]))+sections[k] for k in order)
 top=Reader(encoded);assert top.b[:4]==b'D1PK';top.i=4;assert top.nat()==len(order)
 rr={}
 for k in order:
  n=top.nat();rr[k]=Reader(top.b[top.i:top.i+n]);top.i+=n
 assert top.i==len(encoded)
 hdr=rr['header'];assert hdr.b[:4]==b'D1C1';hdr.i=4
 nd,nh,nt,nl=[hdr.nat() for _ in range(4)]
 recovered_duals=[]
 for _ in range(nd):
  r=rr['dual_dictionary'];d=r.nat();n=r.nat();xs=[];i=0
  for _ in range(n):i+=r.nat();xs.append([i,str(F(unzig(r.nat()),d))])
  recovered_duals.append(xs)
 recovered_descs=[[rr['half_dictionary'].nat() for _ in range(3)] for _ in range(nh)]
 recovered_tree=[rr['tree'].nat() for _ in range(nt)]
 recovered_leaves=[]
 for _ in range(nl):
  r=rr['leaf_counts_denominators'];d,np,nh,ns=[r.nat() for _ in range(4)]
  p=[];code=0
  for _ in range(np):
   code+=rr['product_indices'].nat();q=rr['product_weights'].nat();p.append([code//65,code%65,str(F(q,d))])
  h=[]
  for _ in range(nh):
   descid=rr['half_indices'].nat();q=rr['half_weights'].nat();mp,lo,hi=recovered_descs[descid]
   h.append([mp//13,mp%13,str(F(q,d)),recovered_duals[lo],recovered_duals[hi]])
  s=[]
  for _ in range(ns):
   normal=rr['square_normals'].nat();q=rr['square_weights'].nat();a=[]
   for _ in range(13):a.append(normal%17-8);normal//=17
   assert normal==0;s.append([a,str(F(q,d))])
  recovered_leaves.append(['q',[p,h,s]])
 assert all(r.i==len(r.b) for r in rr.values())
 cursor=[0,0]
 def rebuild():
  v=recovered_tree[cursor[0]];cursor[0]+=1
  if v==0:
   leaf=recovered_leaves[cursor[1]];cursor[1]+=1;return leaf
  mask=v-1;ge=rebuild();le=rebuild();return ['b',[(mask>>i)&1 for i in range(13)],'1/2',ge,le]
 decoded={'alpha':'2/5','orientation':[],'tree':rebuild()}
 assert cursor==[nt,nl] and decoded==source
 assert canon(decoded)==canon(source)
 sizes={k:compress_sizes(bytes(v)) for k,v in sections.items()}
 weights=b''.join(sections[k] for k in ['product_weights','half_weights','square_weights'])
 structural=b''.join(sections[k] for k in order if not k.endswith('_weights'))
 raw_nats=sum(len(str(int(F(q)*d)))+1 for d,p,h,s in leaves for _,q in []) # exact source is separately emitted below
 # Ordinary Lean literal payload: a list of section lists containing decimal naturals.
 lean_parts=[]
 for k in order:
  if k=='header':continue
  reader=Reader(bytes(sections[k]));values=[]
  while reader.i<len(reader.b):values.append(reader.nat())
  lean_parts.append('['+','.join(map(str,values))+']')
 decimal_literal=('def fullData : List (List Nat) := ['+','.join(lean_parts)+']\n').encode()
 generic_names=['Algebra','Capacity','Half','Certificate','Tree','Domain']
 generic=[REPO/'lemmas/E128Session82f0/Compact'/f'{n}.lean' for n in generic_names]
 generic+=[REPO/'lemmas/E128Session82f0/CompactSelection.lean',OWNED/'inputs/VegaDonors.lean']
 generic +=[OWNED/'inputs/inputs'/f'{n}.lean' for n in ['Interpolation','W160Mask','SupportLift']]
 generic_rows=[{'path':str(p.relative_to(REPO)),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())} for p in generic]
 whole=compress_sizes(encoded)
 # Base85 uses only printable bytes; a Lean-safe alphabet can exclude quote/backslash.
 for key,n in list(whole.items()):
  if key.endswith('_bytes') or key=='bytes':whole[key+'_base85_literal_lower_bytes']=ceil(n/4)*5
 report={'status':'EXACT_REVERSIBLE_PYTHON_CODEC_ONLY_NO_LEAN_DECODER_OR_ACCEPTANCE','source_packet_sha256':PIN,'source_packet_bytes':len(raw),'canonical_source_and_decoded_sha256':sha(canon(source)),'all_original_records_including_zero_products_roundtrip_exact':True,'tree_row_order_preserved':True,'graph_alpha_heavy_order_unchanged':True,'counts':{'leaves':nl,'splits':nt-nl,'max_depth':max(depths),'distinct_split_masks':len(set(split_masks)),'distinct_duals':nd,'distinct_half_descriptors':len(descs),'products':sum(len(x[1]) for x in leaves),'halves':sum(len(x[2]) for x in leaves),'squares':sum(len(x[3]) for x in leaves)},'sections':sizes,'combined':whole,'weights_only':compress_sizes(weights),'structure_without_weights':compress_sizes(structural),'decimal_lean_literal_bytes':len(decimal_literal),'decimal_lean_literal_sha256':sha(decimal_literal),'generic_source_closure':generic_rows,'generic_source_bytes':sum(x['bytes'] for x in generic_rows),'upstream_cap_bytes':524288,'additional_decoder_and_final_application_bytes_not_counted':True,'basis_only_size_is_not_complete_certificate_size':True,'elapsed_seconds':time.monotonic()-started}
 out=HERE/'full-domain-codec-report.json';out.write_bytes((json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
 print(json.dumps({k:report[k] for k in ['counts','combined','weights_only','structure_without_weights','decimal_lean_literal_bytes','generic_source_bytes','elapsed_seconds']},sort_keys=True,indent=2))
 print('REPORT_SHA256',sha(out.read_bytes()),'SCRIPT_SHA256',sha(Path(__file__).read_bytes()))

if __name__=='__main__':main()
