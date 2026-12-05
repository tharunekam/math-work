"""Refine only unclosed leaves and independently replay the entire strengthened parent tree."""
from pathlib import Path
import argparse,gzip,hashlib,json,struct,subprocess,tempfile,time
D=Path(__file__).resolve().parent;R=D.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
def refine(case,drop,budget):
 prior=json.loads((D/'single-deletion-counts.json').read_bytes())[case]
 row=next(v for v in prior if v['dropped']==drop);g=row['remaining_guard']
 missing=[tuple(p) for p in json.loads((D/case/(str(drop)+'.open.json')).read_bytes())]
 assert row['open']==len(missing) and len(set(missing))==len(missing)
 frm=R/'input/inputs/formula.cnf';assert sha(frm.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
 base=gzip.decompress((R/'complete-checked'/(case+'.ptree.gz')).read_bytes())
 expect=json.loads((R/'complete-checked'/(case+'-verified.json')).read_bytes())['raw_tree_sha256'];assert sha(base)==expect
 name=case+'-delete-'+str(drop);target=D/name;target.mkdir(exist_ok=True)
 pieces={};info=[]
 with tempfile.TemporaryDirectory() as td:
  out=Path(td)/'out.u16';st=time.monotonic()
  for p in missing:
   cmd=[str(R/'original_tree'),str(frm),str(out),str(budget),*map(str,g+p if isinstance(g,tuple) else g+list(p))]
   pr=subprocess.run(cmd,capture_output=True,text=True);result=json.loads(pr.stdout);meta=dict(path=list(p),result=result)
   if not result['complete']:
    (target/'partial.json').write_text(json.dumps(dict(dropped=drop,guard=g,prior_raw_sha256=sha(base),results=info+[meta]),indent=2)+'\n');print(case,drop,'bounded-open',p,result,flush=True);return
   assert pr.returncode==0;piece=out.read_bytes();assert len(piece)==2*result['operations'];pieces[p]=piece;meta['raw_sha256']=sha(piece);info.append(meta)
  ops=struct.unpack('<'+'H'*(len(base)//2),base);cursor=len(ops);found=set()
  def build(p):
   nonlocal cursor
   cursor-=1;v=ops[cursor]
   if not v:
    if p in pieces:found.add(p);return pieces[p]
    return b'\0\0'
   no=build(p+(-v,));yes=build(p+(v,));return yes+no+struct.pack('<H',v)
  new=build(());assert not cursor and found==set(pieces);out.write_bytes(new)
  q=subprocess.run([str(R/'checked_tree_clean'),str(frm),str(out),*map(str,g)],capture_output=True,text=True,check=True)
  verified=json.loads(q.stdout);assert verified['verified'] and 2*verified['operations']==len(new)
  gz=gzip.compress(new,mtime=0);(target/'proof.ptree.gz').write_bytes(gz)
  receipt=dict(case=case,dropped=drop,guard=g,old_guard_length=len(g)+1,source_sha256=sha(frm.read_bytes()),original_tree_sha256=sha(base),proof_gz_sha256=sha(gz),proof_raw_sha256=sha(new),initial_open=len(missing),refinements=info,independent_replay=verified,independent_checker_sha256=sha((R/'checked_tree.cpp').read_bytes()),producer_sha256=sha((R/'original_tree.cpp').read_bytes()),elapsed=round(time.monotonic()-st,4))
  (target/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
  print(case,drop,'stronger guard',len(g),verified,'refinements',len(missing),'new operations',sum(x['result']['operations'] for x in info),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('case');p.add_argument('drop',type=int);p.add_argument('budget',type=int);a=p.parse_args();refine(a.case,a.drop,a.budget)
