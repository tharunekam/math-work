"""Build the exact, three-file production intake overlay and replay its actual canonical reader."""
import argparse,datetime,hashlib,importlib.util,json,os,subprocess as sp,sys
from pathlib import Path
W=Path(__file__).resolve().parent; D=W/'intake-base'; repo=D/'repo.git'; base=(D/'main.txt').read_text().strip()
def git(*s,data=None):return sp.run(['git','-C',str(repo),*s],input=data,check=True,stdout=sp.PIPE,stderr=sp.PIPE).stdout
def blob(data):return git('hash-object','-w','--stdin',data=data).decode().strip()
def overlay(tree, updates):
 tree_entries={}
 for r in git('ls-tree','-z',tree).split(b'\0'):
  if r:
   desc,name=r.split(b'\t',1);tree_entries[name.decode()]=desc.decode()
 nested={}
 for name,oid in updates.items():
  head,sep,nextname=name.partition('/')
  if sep:nested.setdefault(head,{})[nextname]=oid
  else:tree_entries[head]='100644 blob '+oid
 for name,kids in nested.items():
  child=tree_entries.get(name,'').split()
  childhash=child[-1] if child else git('mktree','--missing',data=b'').decode().strip()
  tree_entries[name]='040000 tree '+overlay(childhash,kids)
 rows=''.join(f'{attr}\t{name}\0'for name,attr in tree_entries.items())
 return git('mktree','-z','--missing',data=rows.encode()).decode().strip()
def main():
 p=argparse.ArgumentParser();p.add_argument('receipt_worker_sha');a=p.parse_args();assert len(a.receipt_worker_sha)==40
 sp.run([sys.executable,str(W/'prepare_intake.py'),str(D/'ready.json'),a.receipt_worker_sha,str(W/'intake')],check=True,stdout=sp.DEVNULL)
 r=json.loads((W/'intake/row.json').read_bytes())
 expected={'verification/oma-publication/ready.json':(W/'intake/ready.json').read_bytes(),r['source']:(W/'solve'/r['path']).read_bytes(),r['receipt']:(W/'accepted/fork/verdict.json').read_bytes()}
 files={name:blob(b)for name,b in expected.items()}; assert files[r['source']]==r['blob'] and files[r['receipt']]==r['receipt_source_blob']
 tree=overlay(git('rev-parse',base+'^{tree}').decode().strip(),files)
 # Test the production reader on a real Git tree, using exactly its declared archive paths.
 spec=importlib.util.spec_from_file_location('w870_real_publisher',D/'oma_publish.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
 o=mod.archive_candidate(str(repo),tree,'verification/oma-publication',r['path'],r['source'],r['sha256'],r['receipt'],r['receipt_sha256'])
 assert o['path']==r['path'] and o['digest']==r['sha256'] and o['source']==expected[r['source']] and o['prerequisite_path']==r['prerequisite_path']
 cmd=['git','-C',str(repo),'-c','user.name=W870 publication','-c','user.email=w870@users.noreply.github.com','commit-tree',tree,'-p',base]
 commit=sp.check_output(cmd,input=b'Archive verified Erd\xc5\x91s 107 registered H4 proof from W870\n').decode().strip()
 diff=git('diff','--name-status','--no-renames',base,commit); paths={l.split('\t')[1]:l[0] for l in diff.decode().splitlines()};assert paths=={p:('M'if p.endswith('/ready.json')else'A')for p in expected}
 receipt={'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'main':base,'worker':a.receipt_worker_sha,'commit':commit,'tree':tree,'changes':paths,'blobs':files,'published_reader_source':git('hash-object',str((D/'oma_publish.py').resolve())).decode().strip(),'real_archive_candidate':'passed','prerequisite':o['prerequisite_path']}
 (W/'intake/production-validated.json').write_text(json.dumps(receipt,indent=2)+'\n')
 print(json.dumps(receipt))
if __name__=='__main__':main()
