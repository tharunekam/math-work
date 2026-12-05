"""Compile original disjoint numeric groups in bounded Lean modules and check their exact joins."""
import argparse,hashlib,json,os,shutil,subprocess,tempfile,time
from pathlib import Path
import re,resource,lzma
D=Path(__file__).resolve().parent;ROOT=D.parents[1];BASE=ROOT/'fast-propagation'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
LEAN='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean'
def run(n,per=6):
    where=D/('F6Strength'+str(n));name='F6Shared'+str(n)
    source=where/(name+'.lean');text=source.read_text()
    manifest=json.loads((where/'lean-independent.json').read_text());assert sha(source)==manifest['lean_source_sha256']
    before,text2=text.split('private def tree_',1);data='private def tree_'+text2
    ns=re.search(r'^namespace (\S+)$',before,re.M)[1];end='\nend '+ns+'\n'
    groups=[];pattern=r'private def tree_([yn]+|root) : Tree := [^\n]+\n\ntheorem at_\1 : ExcludedState [^\n]+ :=\n  exclude_state _ tree_\1 \(by decide \+kernel\)\n'
    delim=[];i=0
    for m in re.finditer(pattern,data):
        space=data[i:m.start()];assert not space.strip();delim.append(space)
        groups.append(m.group());i=m.end()
    footer=data[i:];assert '#print axioms closed' in footer and footer.startswith('\ntheorem at_')
    assert before+''.join(k+g for k,g in zip(delim,groups))+footer==text and len(groups)==manifest['separate_decision_groups']
    files={};names=[]
    for first in range(0,len(groups),per):
        mod=name+'Cells'+str(first//per).zfill(3);names.append(mod)
        files[mod]=before+'\n'.join(groups[first:first+per])+end
    files[name]=''.join('import '+m+'\n' for m in names)+before.partition('\n')[2]+footer.lstrip()
    stage=Path('/tmp/w117-frontier6-shared-formal');stage.mkdir(exist_ok=True)
    output=where/'staged-check';output.mkdir(exist_ok=True)
    lea=os.pathsep.join(map(str,[stage,D,BASE,BASE/'row-mask']))
    env=dict(os.environ)
    if env.get('W117_AUTHENTICATED_RESIDENT')=='1':
        audited=json.loads((D/'local-resident-toolchain.json').read_bytes())
        shared=Path(audited['read_only_prefix'])/'lib/lean'
        assert audited['original']==str(Path(LEAN).parents[1]) and all((shared/f).is_file() for f in ['Init.olean','libleanshared.so'])
        lea+=os.pathsep+str(shared)
        env['LD_PRELOAD']=str(shared/'libleanshared.so')
    env['LEAN_PATH']=lea
    version=subprocess.check_output([LEAN,'--version'],text=True).strip();allrec=[]
    for mod,src in files.items():
        fp=stage/(mod+'.lean');fp.write_text(src);ob=stage/(mod+'.olean');receipt=output/(mod+'.json')
        durable=output/(mod+'.olean.xz')
        if not ob.is_file() and receipt.exists() and durable.is_file():
            previous=json.loads(receipt.read_text())
            if previous.get('exit')==0 and previous['source_sha256']==sha(fp):
                ob.write_bytes(lzma.decompress(durable.read_bytes()))
                assert sha(ob)==previous['object_sha256']
        if ob.exists() and receipt.exists():
            z=json.loads(receipt.read_text())
            if z['source_sha256']==sha(fp) and z['exit']==0 and sha(ob)==z['object_sha256']:allrec.append(z);continue
        log=stage/(mod+'.stdout');cmd=[LEAN,'-j1','-o',mod+'.olean',mod+'.lean'];st=time.monotonic();peak=0;stop=None
        with log.open('wb') as out:
            pr=subprocess.Popen(cmd,env=env,cwd=stage,stdout=out,stderr=subprocess.STDOUT)
            while pr.poll() is None:
                try:
                    rss=int(next(x for x in Path('/proc/'+str(pr.pid)+'/status').read_text().splitlines() if x.startswith('VmRSS:')).split()[1]);peak=max(peak,rss);elapsed=time.monotonic()-st
                    if rss>1350000 or elapsed>210:stop='local capacity';pr.terminate()
                except (OSError,StopIteration):pass
                time.sleep(.18)
        result=dict(source=mod,source_sha256=sha(fp),input_whole_sha256=sha(source),environment=lea,preload=env.get('LD_PRELOAD'),lean=version,cmd=cmd,exit=pr.returncode,seconds=round(time.monotonic()-st,4),sampled_peak_kib=peak,local_stop=stop,stdout=log.read_text())
        if pr.returncode==0:result['object_sha256']=sha(ob)
        receipt.write_text(json.dumps(result,indent=2)+'\n')
        if pr.returncode or 'warning:' in result['stdout'] or 'sorryAx' in result['stdout']:raise RuntimeError(result)
        durable.write_bytes(lzma.compress(ob.read_bytes(),preset=2))
        allrec.append(result);print(mod,result['seconds'],result['sampled_peak_kib'],flush=True)
    assert 'depends on axioms' in allrec[-1]['stdout'] and allrec[-1]['stdout'].count('[')==1
    (output/'complete.json').write_text(json.dumps(dict(source_sha256=sha(source),verified_groups=len(groups),verified_joins=manifest['separate_kernel_joins'],source_conflicts=manifest['source_conflicts'],original_geometry_rows=manifest['geometry_rows'],module_count=len(files),kernel_seconds=sum(q['seconds'] for q in allrec),max_sampled_rss_kib=max(q['sampled_peak_kib'] for q in allrec),final=allrec[-1],objects={q['source']:q['object_sha256'] for q in allrec}),indent=2)+'\n')
if __name__=='__main__':
    import sys
    for n in sys.argv[1:]:run(int(n))

