import json, pathlib, tempfile, datetime, subprocess, concurrent.futures, os
p=pathlib.Path(__file__).resolve().parent;c=json.loads((p/'canonical-inspection.json').read_bytes());env=dict(os.environ,GIT_TERMINAL_PROMPT='0',GIT_NO_LAZY_FETCH='1')
def examine(entry):
 key,owner,head,depth=entry;d=tempfile.mkdtemp(prefix='w04-readonly-head-');subprocess.run(['git','init','--quiet','--bare',d],check=True)
 def git(*args,t=85):return subprocess.run(['git','-c','credential.helper=','-c','gc.auto=0','-c','maintenance.auto=false','-C',d,*args],capture_output=True,text=True,timeout=t,env=env)
 result={}
 try:
  g=git('fetch','--no-tags','--no-write-fetch-head','--depth='+str(depth),'--filter=tree:0','https://github.com/'+owner+'/open-math-agents.git',head)
  result['fetch_exit']=g.returncode;result['fetch_error']=g.stderr[-220:] if g.returncode else None
  if g.returncode==0 and key=='ancestry':
   b=c['candidate_parent']; r=git('merge-base','--is-ancestor',b,head);result['is_ancestor_exit']=r.returncode
   line=[];node=head
   while node!=b and len(line)<25:
    a=git('cat-file','-p',node)
    if a.returncode:break
    line.append(node);parents=[x.split()[1] for x in a.stdout.split('\n\n')[0].splitlines() if x.startswith('parent ')]
    if not parents:break
    node=parents[0]
   result['first_parent_chain']=line+[node];result['reached_exact_base']=node==b
  if key!='ancestry':result['fetched']=g.returncode==0
 except Exception as e:result['error']=type(e).__name__
 return key,result
arr=[('ancestry','lefttosolve2',c['canonical'],12),('fork_sha','tharunekam',c['candidate'],1)]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as e:out=dict(e.map(examine,arr))
(p/'git-ancestry-and-addressability.json').write_text(json.dumps({'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'records':out},indent=2)+'\n')
print(out)
