"""Compile every ordinary module in dependency order, recording sources, actual Lean output, and objects."""
import hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
root=Path.cwd(); results=Path(sys.argv[1]).resolve();results.mkdir(exist_ok=True,parents=True)
plans=json.loads((root/'compile-plan.json').read_text())
def hashfile(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
records=[]
for m in plans:
    start=time.monotonic()
    lean=root/(m+'.lean'); obj=root/(m+'.olean');log=results/(m+'.log');usage=results/(m+'.usage')
    cmd=['lean','-j1','-DElab.async=false','-o',obj.name,lean.name]
    with log.open('w') as f:
        rc=subprocess.run(['/usr/bin/time','-f','%M','-o',str(usage),*cmd],stdout=f,stderr=subprocess.STDOUT).returncode
    text=log.read_text()
    report={'module':m,'command':cmd,'exit':rc,'seconds':round(time.monotonic()-start,3),'peak_kib':usage.read_text().strip(),'source':hashfile(lean),'object':hashfile(obj) if obj.exists() else None,'kernel':re.findall(r"^'.*(?:depends on axioms:.*|does not depend on any axioms.*)$",text,re.M)}
    records.append(report)
    (results/'ordinary-modules.json').write_text(json.dumps(records,indent=2)+'\n')
    if rc or re.search(r'\b(warning|error):|sorryAx|Lean.ofReduceBool',text):
        print(m,text[-7500:],flush=True);sys.exit(1)
    print(m,report['seconds'],report['peak_kib'],flush=True)
assert records[-1]['kernel'] and '.checked' in records[-1]['kernel'][-1]
print(records[-1]['kernel'][-1],flush=True)
