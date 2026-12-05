from pathlib import Path
import subprocess, os, re, json, hashlib, shutil
root=Path.cwd(); formal=root/'formal'; canonical=root/'canonical'; evidence=root/'evidence'/os.environ['BRIDGE']; results=root/'results'
stage=formal/'OMAReductions'; stage.mkdir(exist_ok=True)
for f in (canonical/'reductions').glob('*.lean'): (stage/('R_'+f.stem.replace('.','_')+'.lean')).write_bytes(f.read_bytes())
with (formal/'lakefile.toml').open('a') as f:
    f.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
mod='OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1'
src=formal/'BridgeAudit.lean'
shutil.copy2(evidence/src.name,src)
def run(args,log):
    with (results/log).open('wb') as f:
        z=subprocess.run(args,cwd=formal,stdout=f,stderr=subprocess.STDOUT)
    data=(results/log).read_text(errors='replace')
    if z.returncode: print(data[-18000:],flush=True); raise SystemExit(z.returncode)
    return data
run(['lake','build',mod],'build-canonical-ancestry.log')
cmd=['lake','env','lean','-j1','-DwarningAsError=true',str(src)]
out=run(cmd,'bridge.log')
print(out,flush=True)
assert 'warning:' not in out and 'error:' not in out
allowed={'propext','Classical.choice','Quot.sound'}
for n in ['W250Bridge.outcomeToJoined','W250Bridge.baseUnits_hold','W250Bridge.appendUnits_hold','W250Bridge.semanticToH3','W250InterfaceAudit.registered']:
    m=re.search("'"+re.escape(n)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
    assert m,(n,out)
    assert set(a.strip() for a in (m[1] or '').split(',') if a.strip()) <= allowed
for n in ['BridgeAudit.lean','DirectSuffix.lean','SemanticToH3.lean']: shutil.copy2(evidence/n,results/n)
def digest(f): return hashlib.sha256(f.read_bytes()).hexdigest()
record={'scope':'Conditional seven-pin outcome-to-registered-H3 theorem, including optional extra pins. Numeric solver remains an explicit hypothesis.','source_commit':os.environ['GITHUB_SHA'],'upstream':os.environ['CANONICAL'],'prerequisite':mod,'prerequisite_git_blob':'fed3527ea7c3182327813dc1d80cbc78b6fcfbeb','fc':os.environ['FORMAL'],'sha256':{k:digest(results/k) for k in ['BridgeAudit.lean','SemanticToH3.lean','DirectSuffix.lean']},'command':cmd,'exit_code':0,'output':out,'lean_version':(results/'lean-version.txt').read_text().strip()}
(results/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
