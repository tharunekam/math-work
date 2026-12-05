"""Broaden an authenticated local subcase by solving the complementary polarity of a remaining guard."""
from pathlib import Path
import gzip,hashlib,json,struct,subprocess,sys,tempfile,time
D=Path(__file__).resolve().parent;R=D.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
def run(case,budget,depth):
 frm=R/'input/inputs/formula.cnf';src=D/case;rec=json.loads((src/'receipt.json').read_bytes())
 assert sha(frm.read_bytes())==rec['source_sha256']
 guard=rec['guard'];raw=gzip.decompress((src/'proof.ptree.gz').read_bytes());assert sha(raw)==rec['proof_raw_sha256'];orig=sha(raw);reports=[]
 with tempfile.TemporaryDirectory() as td:
  tmp=Path(td)/'v.u16'
  def check(piece,g):
   tmp.write_bytes(piece)
   c=subprocess.run([str(R/'checked_tree_clean'),str(frm),str(tmp),*map(str,g)],capture_output=True,text=True,check=True);return json.loads(c.stdout)
  for roundno in range(depth):
   trials=[];winners={};prev=sha(raw);start=time.monotonic()
   for v in guard:
    g=[l for l in guard if l!=v]
    # The weak-side complement is enough because the old proof remains available on the other side.
    c=subprocess.run([str(R/'original_tree'),str(frm),str(tmp),str(budget),*map(str,g+[-v])],capture_output=True,text=True)
    got=json.loads(c.stdout);assert got['complete']==(c.returncode==0)
    row=dict(atom=v,**got)
    if got['complete']:
     add=tmp.read_bytes();check_side=check(add,g+[-v]);assert check_side['operations']==got['operations'];row['verified_complement']=check_side;row['raw_sha256']=sha(add);winners[v]=add
    trials.append(row)
   report=dict(input_guard=guard[:],input_raw=prev,search_budget=budget,trials=trials,elapsed=round(time.monotonic()-start,3))
   if not winners:
    reports.append(report);break
   v=min(winners,key=lambda x:len(winners[x]));right=winners[v]
   # Postfix order stores the red branch followed by the blue branch.
   raw=(raw+right if v>0 else right+raw)+struct.pack('<H',abs(v));guard=[x for x in guard if x!=v]
   verdict=check(raw,guard);assert verdict['operations']*2==len(raw)
   report.update(dropped=v,current_remaining=guard[:],new_raw=sha(raw),verdict=verdict);reports.append(report)
   target=src/('complement-'+str(len(guard)));target.mkdir(exist_ok=True)
   gz=gzip.compress(raw,mtime=0);(target/'proof.ptree.gz').write_bytes(gz)
   (target/'receipt.json').write_text(json.dumps(dict(guard=guard,source_sha256=sha(frm.read_bytes()),ancestor=orig,prior_raw_sha256=prev,proof_gz_sha256=sha(gz),proof_raw_sha256=sha(raw),independent_replay=verdict,eliminated_atom=v),indent=2)+'\n')
   (target/'complement-audit.json').write_text(json.dumps(report,indent=2)+'\n')
   print(case,'guard',len(guard),'dropped',v,'added_ops',len(right)//2,'proof_ops',verdict['operations'],'other wins',len(winners)-1,flush=True)
  (src/'complement-trials.json').write_text(json.dumps(reports,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
