"""Compile the neighboring canonical reduction and the exact conditional mass bridge after the stock check."""
from hashlib import sha256
from pathlib import Path
import json,os,re,shutil,subprocess,sys,time

driver=Path(__file__).resolve().parent
canonical,formal,output=(Path(arg).resolve() for arg in sys.argv[1:4])
output.mkdir(parents=True,exist_ok=True)
release=json.loads((driver/'release.json').read_bytes())
assert subprocess.check_output(['git','-C',canonical,'rev-parse','HEAD']).decode().strip()==release['clean_commit']
names=['Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R1','Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2']
modules=[]
for name in names:
    path='reductions/'+name+'.lean'
    oid=subprocess.check_output(['git','-C',canonical,'rev-parse','HEAD:'+path]).decode().strip()
    expected=release['source_blob'] if name.endswith('R2') else release['canonical_source_closure'][path]
    assert oid==expected
    mod='R_'+re.sub('[^A-Za-z0-9]','_',name)
    source=(canonical/path).read_bytes()
    installed=formal/'OMAReductions'/(mod+'.lean')
    installed.write_bytes(source)
    modules.append('OMAReductions.'+mod)
def invoke(label,command):
    start=time.monotonic()
    p=subprocess.run(command,cwd=formal,capture_output=True)
    (output/(label+'.stdout')).write_bytes(p.stdout)
    (output/(label+'.stderr')).write_bytes(p.stderr)
    record={'cwd':str(formal),'command':command,'exit':p.returncode,'seconds':round(time.monotonic()-start,3)}
    (output/(label+'.json')).write_text(json.dumps(record,indent=2)+'\n')
    print(label,p.returncode,p.stdout.decode(errors='replace')[-2200:],p.stderr.decode(errors='replace')[-1600:],flush=True)
    assert p.returncode==0
    return p
invoke('build-canonical-reductions',['lake','build',*modules])
source=driver/'PrimeMassTransfer.lean';obj=output/'PrimeMassTransfer.olean'
p=invoke('fresh-mass-kernel',['lake','env','lean','-j1','-DwarningAsError=true','--root='+str(driver),'-o',str(obj),str(source)])
assert obj.is_file() and obj.stat().st_size and not p.stderr
exports=['Fleet687.PrimeMassTransfer.nonprime_mass_mono','Fleet687.PrimeMassTransfer.mass_of_four_bounds']
found={}
for name in exports:
    m=re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]+)\]",p.stdout.decode())
    assert m,name
    found[name]=[v.strip() for v in m.group(1).split(',')]
    assert set(found[name])<={'propext','Classical.choice','Quot.sound'}
ver=subprocess.check_output(['lake','env','lean','--version'],cwd=formal).decode().strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver
receipt={'exports':found,'lean':ver,'clean_canonical_tree':release['clean_tree'],'clean_commit':release['clean_commit'],'bridge_source_sha256':sha256(source.read_bytes()).hexdigest(),'object_sha256':sha256(obj.read_bytes()).hexdigest(),'parent_reduction':release['source_blob'],'separate_mass_reduction':release['canonical_source_closure']['reductions/'+names[0]+'.lean'],'command':'see fresh-mass-kernel.json','scope':'Conditional on the four exact R2 hypotheses. The unconditional registered target needs all four proof files.'}
(output/'verified.json').write_text(json.dumps(receipt,indent=2)+'\n')
shutil.copyfile(source,output/source.name)
