"""Generate and independently replay both endpoint-colour witnesses for each assigned existing W02 guard."""
import argparse,gzip,hashlib,json,os,pathlib,subprocess,sys,time
from pathlib import Path
ORIGINAL='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
ROSTER='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
def sha(p):
 z=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):z.update(b)
 return z.hexdigest()
def original(out):
 with out.open('w') as f:
  f.write('p cnf 278 21602\n')
  def row(xs):f.write(' '.join(map(str,xs))+' 0\n')
  for length,pol in [(2,-1),(16,1)]:
   for d in range(1,277//length+1):
    for a in range(1,279-length*d):row([pol*(a+t*d) for t in range(length+1)])
  for d in range(1,140):row([-(279-2*d),-(279-d)])
  row([-278]);row([-277]);row(list(range(262,277)))
 assert sha(out)==ORIGINAL
def run(root,src,roster,ids):
 root.mkdir(exist_ok=True);out=root/'original.cnf';original(out);assert sha(roster)==ROSTER
 guards=json.loads(roster.read_text());assert isinstance(guards,list) and len(guards)==2191
 compiler=['cc','-O3','-mpopcnt','-std=c11','-Wall','-Wextra','-Werror',str(src/'resume.c'),'-o',str(root/'resume')]
 subprocess.run(compiler,check=True);subprocess.run(['c++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(src/'audit.cpp'),'-o',str(root/'audit')],check=True)
 empty=root/'empty.u16';empty.write_bytes(b'');witness=root/'witnesses';witness.mkdir(exist_ok=True)
 complete=[];cases=[]
 for i in ids:
  g=guards[i];assert (261 not in g) and (-261 not in g) and 260 in g
  worlds=[]
  for x in [261,-261]:
   name=str(i)+('-red261' if x>0 else '-blue261');prefix=empty;history=[]
   for j,budget in enumerate([3500000,16500000]):
    dst=root/(name+'-'+str(j)+'.u16')
    res=subprocess.run([str(root/'resume'),str(out),str(prefix),str(dst),str(budget),*map(str,g+[x])],capture_output=True,text=True)
    assert res.returncode in [0,20],(res.returncode,res.stdout,res.stderr)
    with dst.open('rb') as extended, prefix.open('rb') as prev:
     for b in iter(lambda:prev.read(1<<20),b''):assert b==extended.read(len(b))
    history.append({'new_word_cap':budget,'prefix_sha256':sha(prefix),'full_sha256':sha(dst),'code':res.returncode,'stdout':res.stdout})
    if prefix!=empty:prefix.unlink()
    prefix=dst
    if res.returncode==20:break
   data=json.loads(subprocess.check_output([str(root/'audit'),str(out),str(prefix),*map(str,g+[x])]))
   closed=not data['open'];assert (closed and res.returncode==20) or (not closed and res.returncode==0)
   assert data['nodes']*2==prefix.stat().st_size
   archive=witness/(name+'.u16.gz')
   with prefix.open('rb') as fi,archive.open('wb') as fo,gzip.GzipFile(filename='',fileobj=fo,mode='wb',compresslevel=3,mtime=0) as z:
    for b in iter(lambda:fi.read(1<<20),b''):z.write(b)
   p={'id':i,'extra':x,'guard':g+[x],'complete':closed,'history':history,'audit':data,'gzip_file':archive.name,'raw_sha256':sha(prefix),'compressed_sha256':sha(archive)}
   (witness/(name+'.json')).write_text(json.dumps(p)+'\n');worlds.append(p);prefix.unlink();print('VERIFIED_SOURCE',i,x,data['nodes'],len(data['open']),flush=True)
  both=all(p['complete'] for p in worlds)
  c={'id':i,'canonical_guard':g,'both_source_worlds_exhausted':both,'source_only_rup_join':None}
  if both:
   c['source_only_rup_join']={'new_clauses':[[-t for t in (g+[x])] for x in [261,-261]],'row':[-t for t in g],'positive_hints':[21603,21604]}
   assignment=set(g)
   for idx,row in enumerate(c['source_only_rup_join']['new_clauses']):
    assert not any(z in assignment for z in row)
    possible=[z for z in row if -z not in assignment]
    if idx==0:assert possible==[-261];assignment.add(possible[0])
    else:assert possible==[]
   complete.append(i)
  cases.append(c)
 (witness/'source-cohort.json').write_text(json.dumps({'source':ORIGINAL,'roster':ROSTER,'complete_case_ids':complete,'cases':cases,'ordinary_lean':False})+'\n')
 print('COMPLETE_ORIGINALS',complete,flush=True)
if __name__=='__main__':
 run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve(),list(map(int,sys.argv[4:])))
