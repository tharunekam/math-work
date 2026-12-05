"""Partition the verified 8.4M-node postfix tree into independently checkable contiguous source slices."""
from array import array
from pathlib import Path
from collections import Counter
import gzip,hashlib,json,struct,sys,time
R=Path(__file__).resolve().parents[1];D=Path(__file__).resolve().parent
raw=gzip.decompress((R/'whole-verified/frontier6.ptree.gz').read_bytes());sha=lambda v:hashlib.sha256(v).hexdigest()
assert sha(raw)=='90638bc0fbf45311821926d3380cbcb5050a7cfa8780323ab4fbc5da3cf12515';ops=array('H');ops.frombytes(raw)
if sys.byteorder!='little':ops.byteswap()
count=len(ops);first=array('I',[0])*count
for i,v in enumerate(ops):
 if v:
  assert v<=278 and i>=2;late=first[i-1];assert late>0;first[i]=first[late-1]
 else:first[i]=i
assert first[-1]==0 and count==8400253
parent=json.loads((R/'complete-checked/r-joined.json').read_bytes())['guard'];results=[]
for cap in [64,256,1024,4096]:
 cuts=[];splits=0;h=hashlib.sha256();t0=time.monotonic();by=Counter();hard=[];lengths=[];maxpath=0
 def visit(i,path):
  global splits,maxpath
  start=first[i];n=(i-start+2)//2
  if n<=cap:
   data=memoryview(raw)[start*2:(i+1)*2];assert len(data)==2*(2*n-1);h.update(data)
   cuts.append([start,i+1,path,sha(data)]);lengths.append(n);maxpath=max(maxpath,len(path));return
  pivot=ops[i];assert pivot and pivot not in map(abs,path) and pivot not in map(abs,parent);splits+=1;x=i-1; y=first[x]-1
  visit(y,path+[pivot]);visit(x,path+[-pivot]);h.update(struct.pack('<H',pivot))
 visit(count-1,[])
 assert h.hexdigest()==sha(raw) and len(cuts)==splits+1 and sum(lengths)==4200127
 data=(json.dumps(dict(format=['start_u16_word','past_last_u16_word','additional_signed_DIMACS_guard','raw_slice_sha256'],original_sha256=sha(raw),parent_original_guard=parent,cap=cap,cuts=cuts),separators=(',',':'))+'\n').encode()
 zipped=gzip.compress(data,compresslevel=4,mtime=0)
 if cap==256:(D/'full-256-slices.json.gz').write_bytes(zipped)
 sizes=sorted(lengths);res=dict(max_conflicts_per_cut=cap,cuts=len(cuts),outside_case_splits=splits,total_original_conflicts=sum(sizes),minimum=sizes[0],median=sizes[len(cuts)//2],maximum=sizes[-1],max_additional_guard=maxpath,expanded_sha256=sha(data),gzip_sha256=sha(zipped),gzip_bytes=len(zipped),verified_rejoined_source_sha256=h.hexdigest(),elapsed=round(time.monotonic()-t0,3));results.append(res);print(res,flush=True)
(D/'partition-receipt.json').write_text(json.dumps(dict(native_original_tree_sha256=sha(raw),source_formula_sha256='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729',original_guard=parent,source_operations=count,variants=results),indent=2)+'\n')

