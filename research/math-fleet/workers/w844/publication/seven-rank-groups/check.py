"""Compile the seven physical anchor certificates and local window offsets jointly."""
import hashlib,json,os,re,subprocess,sys
from datetime import datetime,timezone
from pathlib import Path
from zipfile import ZipFile
ws=Path(os.environ['GITHUB_WORKSPACE'])
fc=ws/'formal';here=Path(__file__).resolve().parent;canonical=ws/'canonical'
out=fc/'.lake/build/lib/lean';results=ws/'results/seven-ranks';results.mkdir(parents=True,exist_ok=True)
canonical_head='2514378562ce578bd80416e5241b10a8b604a987'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=canonical,text=True).strip()==canonical_head
digest=lambda b:hashlib.sha256(b).hexdigest()
def gitblob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def original(rel,expected):
    raw=(canonical/rel).read_bytes();assert gitblob(raw)==expected,(rel,gitblob(raw));return raw
stamp=lambda:datetime.now(timezone.utc).isoformat()
record={'base':canonical_head,'workspace':os.environ['GITHUB_SHA'],'toolchain':subprocess.check_output(['lean','--version'],text=True).strip(),'source_files':{},'imported_graph':{},'commands':[]}
def write(): (results/'receipt.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
with ZipFile(ws/'four-ranks.zip') as z:
    assert digest((ws/'four-ranks.zip').read_bytes())=='71447db0f015614505dc78e6ba8d8bf699b7f5ca14854cd8bbad4f2f1b729b52'
    modules=json.loads(z.read('prefix/modules.json'));assert len(modules)==12
    for row in modules:
        n=row['module'];assert re.fullmatch('W844[A-Za-z0-9]+',n) and row['exit']==0
        data=z.read('prefix-objects/'+n+'.olean');assert digest(data)==row['olean_sha256']
        (out/(n+'.olean')).write_bytes(data);record['imported_graph'][n]=row['olean_sha256']
assert record['imported_graph']['W844AllPrefix']=='08b9dc4a4cafaea5bb46f1fa2eb92ac82c98231864486343b554034dce3225a7'
def run(command,label,obj):
    start=stamp();log=results/(label+'.log')
    with log.open('wb') as stream:r=subprocess.run(command,cwd=fc,stdout=stream,stderr=subprocess.STDOUT)
    raw=log.read_bytes();text=raw.decode('utf-8',errors='replace')
    record['commands'].append({'module':label,'command':command,'start':start,'end':stamp(),'exit':r.returncode,'stdout_sha256':digest(raw),'object_sha256':digest(obj.read_bytes()) if obj.is_file() else None});write();print(label,r.returncode,text[-2200:],flush=True)
    if r.returncode or not obj.is_file() or 'sorryAx' in text:raise RuntimeError('Lean did not accept '+label)
    return ' '.join(text.split())
parent='OeisA247824.conjecture_2.R2.H4.R2'
raw=original('reductions/'+parent+'.lean','441b89e55cdd0707b8abc118f388946bbb8711c5')
stem='R_'+parent.replace('.','_');(fc/'OMAReductions'/(stem+'.lean')).write_bytes(raw)
run(['lake','build','OMAReductions.'+stem],stem,out/'OMAReductions'/(stem+'.olean'))
def module(label,src):
    (fc/(label+'.lean')).write_bytes(src);record['source_files'][label]=digest(src)
    return run(['lake','env','lean','-j','2','-DautoImplicit=true','-DrelaxedAutoImplicit=true','-o',str(out/(label+'.olean')),label+'.lean'],label,out/(label+'.olean'))
small='proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.'
sources=[('W844SevenLow94',small+'H1.lean','fefd5101ff34f069b5e1bba92db2085b5d962cd1'),
         ('W844SevenLow590',small+'H2.lean','c8a22e9041a937d5efda45153220eaab2358115c'),
         ('W844SevenLow10425',small+'H3.lean','9b8cfcbb02906c12a8b0a857bf51089d6a14823b'),
         ('W844SevenOffsetsLow','proofs/'+parent+'.H3.lean','b8f85ff3b7fd4cd4f0b5736448348f1c58477756'),
         ('W844SevenOffsetsHigh','proofs/'+parent+'.H4.lean','25054876984ecc150461ec02df291e94bf74599b')]
module('W844SevenGroups',(here/'W844SevenGroups.lean').read_bytes())
for name,path,expected in sources:
    raw=original(path,expected);lines=raw.decode().splitlines(keepends=True)
    t=max(i for i,s in enumerate(lines) if s.startswith('import '))+1
    body=''.join(lines[t:]);assert '_root_.' not in body and body.count('theorem OMA.solution :')==1
    source=''.join(lines[:t])+'\nnamespace '+name+'\n'+body.replace('theorem OMA.solution :','theorem result :',1)+'\nend '+name+'\n'
    module(name,source.encode())
report=module('W844SevenVerified',(here/'W844SevenVerified.lean').read_bytes())
for th in ['counts','exclusions']:
    assert "'W844SevenVerified."+th+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in report
(results/'W844SevenVerified.olean').write_bytes((out/'W844SevenVerified.olean').read_bytes())
record['result']='78 unconditional prime counts and candidate exclusions';write()
