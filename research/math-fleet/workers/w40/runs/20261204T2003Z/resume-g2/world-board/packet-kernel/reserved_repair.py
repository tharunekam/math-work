"""Repair the two reserved bindings and check the exact physical outer source with one terminal premise."""
from hashlib import sha1,sha256
from pathlib import Path
import base64
import json
import lzma
import os
import re
import subprocess
import sys
import time

BASE=Path(__file__).resolve().parent
NAME="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean"
TARGET="OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1"
DOC="/-! # A finite geometric certificate for the Erdős 107 reduction\n\nThe signed-literal columns track the original worlds through the geometric rank certificate.\n-/"
EXPECTED="4d407d3ec9accf47b98c1dba1ee927e62a8ca8248169ecf289f640c1b4d0d8bb"
def sha(data):return sha256(data).hexdigest()
def blob(data):return sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def emit(tag,raw):
    encoded=base64.b64encode(raw).decode()
    for i in range(0,len(encoded),8192):
        print(tag,i//8192,encoded[i:i+8192],flush=True)


def make(out):
    inp=(BASE/(NAME+".xz")).read_bytes()
    assert sha(inp)=="b326f6bfbec4672ee2347b3eb8322eccf3dac17799881a3f86d01cc9469cfce5"
    original=lzma.decompress(inp)
    assert len(original)==358015 and sha(original)==EXPECTED
    (out/"original").mkdir(parents=True,exist_ok=True)
    (out/"original"/NAME).write_bytes(original)
    text=original.decode()
    before=[(i+1,line) for i,line in enumerate(text.splitlines()) if re.search(r"\bvariables\b",line)]
    assert len(before)==2 and len(re.findall(r"\bvariables\b",text))==2
    assert "(variables : Nat)" in before[0][1] and "(seed t variables)" in before[1][1]
    assert text.count("/-!")==2 and text.startswith("import OMAReductions.")
    text=re.sub(r"\bvariables\b","vars",text).replace("/-!","/-")
    first,body=text.split("\n",1)
    text=first+"\n\n"+DOC+"\n\n"+body
    assert text.count("/-!")==1 and re.search(r"\bvariables\b",text) is None
    assert text.count("simp [physicalColumn,Nat.and_assoc]")==1
    text=text.replace("simp [physicalColumn,Nat.and_assoc]", "simp [physicalColumn]")
    raw=text.encode();packed=lzma.compress(raw)
    (out/"repaired").mkdir(exist_ok=True)
    (out/"repaired"/NAME).write_bytes(raw);(out/"repaired"/(NAME+".xz")).write_bytes(packed)
    print('IDENTIFIER_REPAIR',before,flush=True)
    upstream=Path('upstream').resolve()
    path=upstream/'proofs'/NAME;path.parent.mkdir(exist_ok=True);path.write_bytes(raw)
    cm=[sys.executable,'-I','tools/lint.py','proofs/'+NAME,'data/catalog.json']
    l=subprocess.run(cm,cwd=upstream,capture_output=True,text=True)
    print(l.stdout,l.stderr,flush=True);rs=json.loads(l.stdout)
    assert l.returncode==0 and rs['ok'] and rs['theorem']=='OMA.solution' and rs['target']==TARGET and rs["errors"]==[]
    m=dict(original_bytes=len(original),original_sha256=sha(original),original_git_blob=blob(original),
       fixed_bytes=len(raw),fixed_sha256=sha(raw),fixed_git_blob=blob(raw),
       fixed_xz_bytes=len(packed),fixed_xz_sha256=sha(packed),fixed_xz_git_blob=blob(packed),
       renamed=before,removed_unused_simp_argument="Nat.and_assoc in clipped",module_docs=1,converted_secondary_docs=2,lint=rs,upstream="08673a086d873c7356819d670227d6bc3c7516d8")
    (out/'repair.json').write_text(json.dumps(m,indent=2)+'\n')
    print('W40_REPAIRED_SOURCE '+json.dumps(m,separators=(',',':')),flush=True)
    emit('W40_CORRECTED_XZ',packed)


def outer(out):
    raw=(out/'repaired'/NAME).read_bytes();m=json.loads((out/'repair.json').read_bytes())
    assert sha(raw)==m['fixed_sha256']
    s=raw.decode()
    pattern=r'def b(\d+) := advance (initial|b\d+) (\d+) (\d+) \(by\n  refine ⟨\?v,\?e⟩\n  case e => conv => lhs; reduce\)'
    stages=list(re.finditer(pattern,s))
    assert len(stages)==147
    for n,t in enumerate(stages,1):
        assert int(t[1])==n and t[2]==('initial' if n==1 else 'b'+str(n-1))
    conditional=re.sub(pattern,lambda t:f"def b{t[1]} := advance {t[2]} {t[3]} {t[4]} ⟨_,rfl⟩",s)
    old='def checked : PLift (closed = true) := ⟨by decide +kernel⟩'
    new='def checked (terminal : closed = true) : PLift (closed = true) := ⟨terminal⟩'
    assert conditional.count(old)==1
    conditional=conditional.replace(old,new)
    old='theorem OMA.solution : '+TARGET+' :=\n  W40FullCover.exactTarget W40Joint.checked.down'
    new='theorem OMA.solution (terminal : W40Joint.closed = true) : '+TARGET+' :=\n  W40FullCover.exactTarget (W40Joint.checked terminal).down'
    assert conditional.count(old)==1
    conditional=conditional.replace(old,new)
    conditional+='\nexample : W40Joint.closed = true → '+TARGET+' := OMA.solution\n#print axioms OMA.solution\n'
    name='PackedFullOuter.lean';(out/name).write_text(conditional)
    lean=str(Path(sys.argv[3]).resolve())
    cmd=[lean,'-j1','-DElab.async=false','-DautoImplicit=true','-DrelaxedAutoImplicit=true','-s','131072','-o','PackedFullOuter.olean',name]
    t=time.monotonic()
    proc=subprocess.run(cmd,cwd=out,capture_output=True,text=True,timeout=1200)
    log=proc.stdout+proc.stderr
    (out/'full-outer.log').write_text(log)
    print(log,flush=True)
    rec=dict(command=cmd,source_sha256=sha(raw),conditional_sha256=sha(conditional.encode()),stages=147,exact_target=TARGET,
       only_premise='W40Joint.closed = true',changed_stage_witnesses='The exact same 147 transition expressions were given reflexivity witnesses, leaving the final Boolean computation symbolic.',
       exit=proc.returncode,elapsed_seconds=round(time.monotonic()-t,3),stdout=proc.stdout,stderr=proc.stderr,
       version=subprocess.check_output([lean,'--version'],text=True).strip())
    if not proc.returncode:rec['olean_sha256']=sha((out/'PackedFullOuter.olean').read_bytes())
    (out/'full-outer.json').write_text(json.dumps(rec,indent=2)+'\n')
    assert proc.returncode==0 and not proc.stderr and "'OMA.solution' depends on axioms:" in proc.stdout
    assert not any(k in log for k in ['error:','warning:','sorryAx'])
    axs=re.search(r"'OMA.solution' depends on axioms: \[([^\]]*)\]",proc.stdout)
    assert axs and set(axs[1].split(', '))<={'propext','Classical.choice','Quot.sound'}
    print('W40_REPAIRED_OUTER '+json.dumps(rec,separators=(',',':')),flush=True)


if __name__=='__main__':
    out=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
    if sys.argv[1]=='materialize':make(out)
    elif sys.argv[1]=='outer':outer(out)
    else:raise ValueError('unknown action')
