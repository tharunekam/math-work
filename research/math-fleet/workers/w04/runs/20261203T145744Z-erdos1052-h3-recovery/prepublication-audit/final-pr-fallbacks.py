import pathlib,json,subprocess,os,datetime,tempfile,concurrent.futures
p=pathlib.Path(__file__).resolve().parent;f=p/'PR-proof-tree-inspection.json';d=json.loads(f.read_bytes());targets=[(n,v) for n,v in d['records'].items() if 'error' in v];env=dict(os.environ,GIT_TERMINAL_PROMPT='0');remote='https://github.com/lefttosolve2/open-math-agents.git'
def one(entry):
 n,v=entry;repo=tempfile.mkdtemp(prefix='w04-pr-ref-read-')
 def cmd(*a,t=80):return subprocess.run(['git','-c','credential.helper=','-c','protocol.version=2','-c','gc.auto=0','-c','maintenance.auto=false','-C',repo,*a],env=env,capture_output=True,text=True,timeout=t)
 cmd('init','--bare','--quiet')
 try:
  r=cmd('fetch','--no-tags','--depth=1','--filter=blob:none',remote,'refs/pull/'+n+'/head')
  if r.returncode:return n,{'native_error':r.stderr[-250:]}
  h=cmd('rev-parse','FETCH_HEAD');pt=cmd('rev-parse','FETCH_HEAD:proofs')
  if pt.returncode: assert cmd('ls-tree','FETCH_HEAD','--','proofs').stdout==''
  obs=cmd('ls-tree','-r','FETCH_HEAD','--',*d['checked_paths']);assert not obs.returncode
  return n,{'head':h.stdout.strip(),'method':'advertised PR head whole Git tree','proofs_tree':pt.stdout.strip() if not pt.returncode else None,'hits':obs.stdout.splitlines()}
 except Exception as e:return n,{'native_error':type(e).__name__}
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:r=dict(ex.map(one,targets))
for n,val in r.items():
 if 'hits' in val:d['records'][n]=val
 else:d['records'][n].update(val)
d['resolved_at']=datetime.datetime.now(datetime.timezone.utc).isoformat();f.write_text(json.dumps(d,indent=2)+'\n')
print('hits',[(n,v['hits']) for n,v in d['records'].items() if v.get('hits')],'unresolved',[(n,v) for n,v in d['records'].items() if 'error' in v],flush=True)
