"""Size a hybrid stream bound to root's completed exact all-leaf RREF audit.

This does not rerun RREF or claim a Lean decoder. Baseline geometry/tree and
raw coefficient sections reproduce the authenticated reversible codec exactly.
Every selected basis descriptor is bound to the same exact leaf and signed path.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm,ceil
import hashlib,json,importlib.util,time
HERE=Path(__file__).resolve().parent;OWNED=HERE.parents[1];REPO=OWNED.parents[2]
sha=lambda b:hashlib.sha256(b).hexdigest();canon=lambda x:json.dumps(x,separators=(',',':')).encode()
cp=HERE/'full-domain-codec.py';assert sha(cp.read_bytes())=='e658ba091adc338965d53efd648f2443f0819b5c302727c8b02833b757c64677'
spec=importlib.util.spec_from_file_location('full_codec',cp);C=importlib.util.module_from_spec(spec);spec.loader.exec_module(C)
uvar=C.uvar;zig=C.zig
p=OWNED/'search/full-2-5/full-2-5-compressed.json';raw=p.read_bytes();assert sha(raw)==C.PIN;source=json.loads(raw)
bp=OWNED/'review/basis-weight-all-leaves.json'
import gzip
bb=bp.read_bytes() if bp.exists() else gzip.decompress(bp.with_suffix('.json.gz').read_bytes())
assert sha(bb)=='35bfda0ca1915c50cdcf017c11882a53417f708532193cb5209d8738fb13feac'
basis=json.loads(bb);assert basis['packet_sha256']==C.PIN
basis_by_index={v['leaf_index']:v for v in basis['leaves']};assert len(basis_by_index)==1694
duals=[];dual_ids={};descs=[];desc_ids={};leaves=[];tree=[];paths=[]
def dual(xs):
 k=canon(xs)
 if k not in dual_ids:dual_ids[k]=len(duals);duals.append(xs)
 return dual_ids[k]
def go(n,path):
 if n[0]=='b':
  _,a,b,ge,le=n;tree.append(sum(v<<i for i,v in enumerate(a))+1)
  go(ge,path+[[a,b]]);go(le,path+[[[-x for x in a],str(-F(b))]])
 else:
  tree.append(0);i=len(leaves);r=basis_by_index[i]
  assert sha(canon(n))==r['original_leaf_sha256'] and sha(canon(path))==r['signed_path_sha256']
  assert r['decoded_weights_exactly_equal_original']
  p,h,s=n[1];d=lcm(*[F(x[2]).denominator for x in p+h],*[F(x[1]).denominator for x in s])
  pp=[[i*65+j,int(F(q)*d)] for i,j,q in p];hh=[];ss=[]
  for m,v,q,lo,hi in h:
   desc=(m*13+v,dual(lo),dual(hi))
   if desc not in desc_ids:desc_ids[desc]=len(descs);descs.append(desc)
   hh.append([desc_ids[desc],int(F(q)*d)])
  for a,q in s:ss.append([sum((x+8)*17**j for j,x in enumerate(a)),int(F(q)*d)])
  leaves.append([d,pp,hh,ss]);paths.append(path)
go(source['tree'],[])
sections={n:bytearray() for n in ['header','dual_dictionary','half_dictionary','tree','leaf_counts_denominators','product_indices','product_weights','half_indices','half_weights','square_normals','square_weights']}
sections['header'].extend(b'D1C1')
for n in [len(duals),len(descs),len(tree),len(leaves)]:sections['header'].extend(uvar(n))
for xs in duals:
 d=lcm(*(F(q).denominator for i,q in xs));b=sections['dual_dictionary'];b.extend(uvar(d));b.extend(uvar(len(xs)));last=0
 for i,q in xs:b.extend(uvar(i-last));last=i;b.extend(uvar(zig(int(F(q)*d))))
for desc in descs:
 for x in desc:sections['half_dictionary'].extend(uvar(x))
for x in tree:sections['tree'].extend(uvar(x))
for d,p,h,s in leaves:
 for x in [d,len(p),len(h),len(s)]:sections['leaf_counts_denominators'].extend(uvar(x))
 last=0
 for k,q in p:sections['product_indices'].extend(uvar(k-last));last=k;sections['product_weights'].extend(uvar(q))
 for k,q in h:sections['half_indices'].extend(uvar(k));sections['half_weights'].extend(uvar(q))
 for k,q in s:sections['square_normals'].extend(uvar(k));sections['square_weights'].extend(uvar(q))
def pack(ss):return b'D1PK'+uvar(len(ss))+b''.join(uvar(len(v))+v for v in ss.values())
assert sha(pack(sections))=='34d10b79c946eca20a7678f0d702807a2b9301eb89174b32c4abd983999aa120'
hybrid={k:bytearray(v) for k,v in sections.items() if k not in ['leaf_counts_denominators','product_weights','half_weights','square_weights']}
hybrid['leaf_counts']=bytearray();hybrid['weight_modes']=bytearray();hybrid['raw_denominator_dictionary']=bytearray();hybrid['raw_denominator_indices']=bytearray();hybrid['raw_weights']=bytearray();hybrid['basis_zero_mask_dictionary']=bytearray();hybrid['basis_zero_mask_indices']=bytearray()
den_ids={};dens=[];mask_ids={};masks=[];selected=[]
for i,(d,p,h,s) in enumerate(leaves):
 for x in [len(p),len(h),len(s)]:hybrid['leaf_counts'].extend(uvar(x))
 r=basis_by_index[i]
 choose=r['basis_descriptor_varint_bytes']<r['old_common_integer_weight_varint_bytes']
 hybrid['weight_modes'].extend(uvar(int(choose)))
 if choose:
  desc=r['descriptor'];assert desc['free_weights']==[] and r['free_variables']==0
  mask=int(desc['zero_coefficient_bitmask'])
  if mask not in mask_ids:mask_ids[mask]=len(masks);masks.append(mask)
  hybrid['basis_zero_mask_indices'].extend(uvar(mask_ids[mask]));selected.append(i)
 else:
  if d not in den_ids:den_ids[d]=len(dens);dens.append(d)
  hybrid['raw_denominator_indices'].extend(uvar(den_ids[d]))
  for _,q in p+s+h:hybrid['raw_weights'].extend(uvar(q))
for x in dens:hybrid['raw_denominator_dictionary'].extend(uvar(x))
for x in masks:hybrid['basis_zero_mask_dictionary'].extend(uvar(x))
encoded=pack(hybrid);sizes=C.compress_sizes(encoded)
for key,n in list(sizes.items()):
 if key=='bytes' or key.endswith('_bytes'):sizes[key+'_base85_literal_lower_bytes']=ceil(n/4)*5
basereport=json.loads((HERE/'full-domain-codec-report.json').read_bytes())
report={'status':'HYBRID_SIZE_MEASUREMENT_BOUND_TO_PRIOR_EXACT_RREF_AUDIT_NO_LEAN_DECODER','packet_sha256':C.PIN,'basis_report_sha256':sha(bb),'baseline_stream_exactly_reproduced':True,'all_1694_leaf_and_signed_path_hashes_match_basis_report':True,'all_selected_basis_weights_exactly_reconstructed_in_prior_root_audit':True,'rref_not_repeated':True,'raw_weight_leaves':len(leaves)-len(selected),'basis_weight_leaves':len(selected),'basis_selected_indices':selected,'distinct_raw_denominators':len(dens),'distinct_basis_zero_masks':len(masks),'all_selected_basis_leaves_have_no_free_variables':True,'sizes':sizes,'sections':{k:C.compress_sizes(bytes(v)) for k,v in hybrid.items()},'generic_source_bytes':basereport['generic_source_bytes'],'upstream_cap_bytes':524288,'simple_uncompressed_base85_plus_generic_bytes':sizes['bytes_base85_literal_lower_bytes']+basereport['generic_source_bytes'],'best_measured_xz_base85_plus_generic_bytes':sizes['xz_lzma2_bytes_base85_literal_lower_bytes']+basereport['generic_source_bytes'],'decoder_and_final_application_source_bytes_excluded':True,'compression_algorithms_measured_not_implemented_in_lean':True,'kernel_runtime_tested':False,'lean_acceptance':False}
p=HERE/'full-domain-hybrid-report.json';p.write_bytes((json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({k:report[k] for k in ['raw_weight_leaves','basis_weight_leaves','distinct_raw_denominators','distinct_basis_zero_masks','sizes','generic_source_bytes','simple_uncompressed_base85_plus_generic_bytes','best_measured_xz_base85_plus_generic_bytes']},sort_keys=True,indent=2))
print('REPORT_SHA256',sha(p.read_bytes()),'SCRIPT_SHA256',sha(Path(__file__).read_bytes()))
