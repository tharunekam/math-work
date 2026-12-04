import collections,concurrent.futures,json,re,subprocess,tarfile,sys
from pathlib import Path
dest=Path(__file__).parent
repos=['AxiomMath/Weil','formal-arithmetic-geometry/weil-conjectures']
def download(u):
 return subprocess.check_output(['curl','-fsSL','--max-time','30',u],stderr=subprocess.DEVNULL)
def inspect(repo):
 idx=repo.split('/')[0]; branch='main' if idx=='AxiomMath' else 'master'; root='https://api.github.com/repos/'+repo
 tip=json.loads(download(root+'/commits/'+branch)); sha=tip['sha']; treeid=tip['commit']['tree']['sha']
 raw='https://raw.githubusercontent.com/'+repo+'/'+sha+'/'
 paths=['lean-toolchain','lake-manifest.json','README.md','lakefile.toml']
 with concurrent.futures.ThreadPoolExecutor(4) as ex:
  todo={p:ex.submit(download,raw+p) for p in paths};raws={}
  for p,v in todo.items():
   try: raws[p]=v.result().decode()
   except: pass
 man=json.loads(raws.get('lake-manifest.json','{"packages":[]}'))
 info={'repo':repo,'commit':sha,'commit_date':tip['commit']['committer']['date'],'tree':treeid,'toolchain':raws.get('lean-toolchain','').strip(),'packages':[{k:v.get(k) for k in ('name','url','rev','inputRev')} for v in man['packages']],'README_relevant':[s for s in raws.get('README.md','').splitlines() if re.search('Lang.Weil|projective|point.count|smooth|axiom|sorry|verif|assum|conditional|affine|check|proof',s,re.I)][:33],'trees_checked':0,'lean_files':0,'lean_bytes':0,'candidate_paths':[],'matches':{},'placeholder_counts':collections.Counter(),'placeholder_file_examples':collections.defaultdict(list)}
 o=subprocess.Popen(['curl','-fsSL','--max-time','130','https://codeload.github.com/'+repo+'/tar.gz/'+sha],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 try:
  with tarfile.open(fileobj=o.stdout,mode='r|gz') as t:
   for item in t:
    if not item.isfile():continue
    path=item.name.split('/',1)[-1];info['trees_checked']+=1
    if not path.endswith('.lean'):continue
    info['lean_files']+=1;info['lean_bytes']+=item.size
    s=t.extractfile(item).read().decode(errors='replace')
    if re.search(r'LangWeil|PointCount|HasseWeil|WeilConjectures\.lean$|DeligneI\.lean|RiemannHypothesis\.lean|Statements\.lean$',path,re.I): info['candidate_paths'].append(path)
    for k in ['sorry','axiom','admit','native_decide','sorryAx','unsafe']:
     n=len(re.findall(r'^\s*(?:(?:public|private|protected|noncomputable)\s+)*'+k+r'\b' if k in ('axiom','unsafe') else r'\b'+k+r'\b',s,re.M))
     if n:
      info['placeholder_counts'][k]+=n
      if len(info['placeholder_file_examples'][k])<8: info['placeholder_file_examples'][k].append([path,n])
    hits=[]
    for i,line in enumerate(s.splitlines()):
     if re.search(r'lang[ ._–—-]?weil|hooley|schmidt estimate|hasse[ ._–—-]?weil bound|point.count.{0,20}(error|bound|asymptotic|estimat)|(?:error|bound|asymptotic|estimat).{0,20}point.count|normalized.point.count|card.{0,16}rational.points.{0,12}(le|lt|tendsto)',line,re.I):
      hits.append([i+1,line.strip()[:240]])
    if hits: info['matches'][path]=hits[:20]
 finally:
  o.stdout.close();err=o.stderr.read().decode();code=o.wait()
 info['archive_curl_exit']=code;info['archive_error']=err[-200:]
 (dest/(idx+'.json')).write_text(json.dumps(info,indent=2,ensure_ascii=False)+'\n')
 print(repo,sha,info['toolchain'],info['lean_files'],info['lean_bytes'],info['archive_curl_exit'],len(info['matches']),flush=True)
for x in concurrent.futures.ThreadPoolExecutor(2).map(inspect,sys.argv[1:] or repos): pass
