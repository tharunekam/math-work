"""Compare the donor-free physical pairs directly with the eleven explicitly fingerprinted earlier clause files."""
import argparse,base64,hashlib,importlib.util,json,struct,zlib
from importlib.machinery import SourceFileLoader
from pathlib import Path
import numpy as np
N=2187
def read(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def dec(s):return zlib.decompress(base64.b64decode(s))
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('geometry',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 h=a.geometry/'host-supply';w=h/'global-short/bare-companions';mod=SourceFileLoader('clauses',str(h/'fixed-donor-clause-horn.py')).load_module()
 new=read(w/'bare-pairs.json');raw=dec(new['uleb_zlib_base64']);assert sha(raw)==new['uleb_sha256']
 def numbers(b):
  value=n=0
  for x in b:
   value+=(x%128)<<n
   if x<128:yield value;value=n=0
   else:n+=7
  assert n==0
 rank=lambda x,y:((min(x,y)<<23)|max(x,y))
 keys=np.zeros(new['directed_pairs'],dtype='<u8');pos=0;oldhash=hashlib.sha256();it=iter(numbers(raw))
 for k in it:
  n=next(it);cs=np.cumsum(np.fromiter(it,dtype='<u4',count=n),dtype=np.uint32)
  oldhash.update(struct.pack('<II',k,n));oldhash.update(cs.tobytes())
  keys[pos:pos+n]=(np.minimum(np.uint64(k),cs.astype('<u8'))<<np.uint64(23))|np.maximum(np.uint64(k),cs.astype('<u8'));pos+=n
 assert pos==len(keys) and oldhash.hexdigest()==new['canonical_root_count_list_sha256']
 keys=np.unique(keys);assert len(keys)==new['distinct_unordered_pairs']
 overlap=np.zeros(len(keys),dtype='?');sources={}
 for label in ['old','triangles','p0','p1','p2','p3','53fde84a64f9a1af057a08742e2c6b34f0371fd9','4fc174230852dc9c4e5caef9600d30b2650b5977','2424','5035','8621']:
  filename=a.geometry/('clause-'+label+'.cache');frozen=filename.read_bytes();rows=mod.clauses(label,json.loads(frozen));original=[];ones=set();seen=0
  for ls in rows:
   seen+=1
   if len(ls)==1:ones.add(ls[0])
   if len(ls)==2:original.append(rank(*ls))
  arr=np.unique(np.asarray(original,dtype='<u8'));idx=np.searchsorted(keys,arr);idx[idx==len(keys)]=0;hits=np.unique(idx[keys[idx]==arr]);overlap[hits]=True
  if ones:
   matched=np.isin(keys>>np.uint64(23),list(ones))|np.isin(keys&np.uint64((1<<23)-1),list(ones));overlap |=matched
  sources[label]=dict(archive_sha256=sha(frozen),all_clauses=seen,binaries=len(arr),matching_pairs=len(hits),unary_subsumption=int(matched.sum()) if ones else 0)
 membership=read(h/'global-short/bare-665610.json');mask=dec(membership['bitmask_zlib_base64']);live=np.unpackbits(np.frombuffer(mask,dtype='u1'),bitorder='little');
 l=keys>>np.uint64(23);r=keys&np.uint64((1<<23)-1);single=(live[l]|live[r]).astype(bool);assert not single.any()
 targets={}
 for k in [246581,861356,2836596,2836572]:
  targets[k]=int(np.count_nonzero((l==k)|(r==k)))
 out=dict(scope='Exact comparison only with the eleven listed frozen clause files and the 665610 signed unary bitmap',bare_pairs=len(keys),matching_or_subsumed=int(overlap.sum()),absent_from_these_files=int(np.count_nonzero(~overlap)),subsumed_by_signed_665610=int(single.sum()),frozen_abs_sha256=sha(mask),common_earlier_formulae=sources,root_appearance_for_specific_anchors=targets,sorted_unordered_uint64_sha256=sha(keys.tobytes()))
 a.out.write_text(json.dumps(out,separators=(',',':'))+'\n');print(len(keys),out['matching_or_subsumed'],out['absent_from_these_files'],targets)
if __name__=='__main__':main()
