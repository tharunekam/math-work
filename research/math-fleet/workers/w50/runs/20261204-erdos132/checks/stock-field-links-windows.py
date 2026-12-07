"""Check each new theorem on the literal original data with a second stock compiler.

Only expensive old theorem bodies, graded by the separate full-source Linux
workflow, are omitted from its imported data modules. Every definition and all
three new theorem bodies per row are compiled unchanged. Reject any other edits.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
work, receipt = (Path(v).resolve() for v in sys.argv[2:4])
work.mkdir()
receipt.mkdir()
cert = root/'certificates'/'eleven-core'
commit = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
version = subprocess.check_output(['lean','--version'],text=True).strip()
assert '4.33.1' in version and '819816b2' in version
sources = []
for key in ['FourCoefficient','FieldSpoke','FieldQuota','FieldTables','FieldSpokeAnchorCover']:
    f=root/'finite'/(key+'.lean')
    shutil.copyfile(f,work/f.name)
    sources.append(key)
projection = []
for count, folder, prefix in [(20,'spoke-lean','FieldSpokePage'),(8,'quota-lean','FieldQuotaPage')]:
    old_count=0
    for i in range(count):
        name=prefix+str(i)
        original=cert/folder/(name+'.lean')
        text=original.read_text(encoding='utf-8')
        lines=[]
        removed=[]
        for line in text.splitlines(keepends=True):
            if re.fullmatch(r'theorem \w+_(?:covered|checked) : [^\n]+ := by decide \+kernel\s*',line):
                removed.append(line.strip())
                old_count+=1
            elif re.fullmatch(r'#print axioms \w+_(?:covered|checked)\s*',line):
                removed.append(line.strip())
            else:
                lines.append(line)
        actual=''.join(lines)
        assert '\ntheorem ' not in actual and actual.count('\ndef ') > 0
        (work/(name+'.lean')).write_bytes(actual.encode('utf-8'))
        sources.append(name)
        projection.append(dict(module=name,
              original_sha256=hashlib.sha256(original.read_bytes()).hexdigest(),
              projected_sha256=hashlib.sha256(actual.encode()).hexdigest(),removed=removed))
    assert old_count==159,(prefix,old_count)
(receipt/'input-projection.json').write_text(json.dumps(projection,indent=2)+'\n',encoding='utf-8')
pages=sorted((cert/'table-links').glob('FieldTableLink*.lean'))
assert len(pages)==20
declarations=sum(k.read_text(encoding='utf-8').count('#print axioms') for k in pages)
assert declarations==477
for f in pages:
    shutil.copyfile(f,work/f.name)
    sources.append(f.stem)
for name in sources:
    f=work/(name+'.lean')
    cmd=['lean','-j1','-s','65536','-o',name+'.olean',f.name]
    result=subprocess.run(cmd,cwd=work,env=dict(os.environ,LEAN_PATH='.'),stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
    out=result.stdout
    ax=[s for s in out.splitlines() if 'depends on axioms:' in s or 'does not depend on any axioms' in s]
    ok=len(ax)==f.read_text(encoding='utf-8').count('#print axioms') and result.returncode==0
    ok=ok and not any(bad in out for bad in ['sorryAx','error:','warning:'])
    for line in ax:
        if 'depends on axioms:' in line:
            items=line.partition('depends on axioms:')[2].strip().strip('[]').split(',')
            ok=ok and {v.strip() for v in items}<={'propext','Quot.sound','Classical.choice'}
    (receipt/(name+'.json')).write_text(json.dumps(dict(research_commit=commit,lean=version,
        command=cmd,source_sha256=hashlib.sha256(f.read_bytes()).hexdigest(),stdout=out,
        exit_status=result.returncode,clean=ok),indent=2)+'\n',encoding='utf-8')
    print(name,result.returncode,out,flush=True)
    if not ok: raise SystemExit(1)
print('Accepted 477 new declarations on all 159 original models with 318 original prior proofs audited separately.')
