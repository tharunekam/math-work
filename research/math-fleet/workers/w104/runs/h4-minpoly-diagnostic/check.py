"""Check every H4 research module under the exact Mathlib and canonical statement."""
from hashlib import sha256
import json, os, shutil, subprocess, re
from pathlib import Path

base=Path(os.environ['GITHUB_WORKSPACE'])
packet=Path(__file__).resolve().parent
sources=base/'compiled-sources'
results=base/'results'
results.mkdir(exist_ok=True)
manifest=json.loads((packet/'manifest.json').read_text())
shutil.copytree(packet/'inputs',sources)
statement=sources/'OMAStatements/S_oeis_a401119.lean'
statement.parent.mkdir(parents=True)
shutil.copyfile(base/'checker/statements/oeis-a401119.lean',statement)
audit=sources/'Audit.lean'
audit.write_text('''import FleetResearch.W104.A401119.DifferentialResultant
import FleetResearch.W104.A401119.CanonicalGcd
import FleetResearch.W104.A401119.OrbitWeights
import FleetResearch.W104.A401119.MinpolyWeights
#print axioms A401119.DifferentialResultant.diffUnif_le_four_iff_resultant
#print axioms A401119.SplitEliminant.resultant_projection_dvd_iff
#print axioms A401119.OrbitWeights.count_all_orbits
#print axioms A401119.MinpolyWeights.fibre_card_eq_degree_ratio
#print axioms A401119.GcdFibres.gcd_degree_eq_fibre_card
#print axioms A401119.CanonicalGcd.diffUnif_le_iff_binary_gcd
''')
records=[]
paths=[statement]
for mod in manifest['modules']:
    p=sources/mod['path']
    assert sha256(p.read_bytes()).hexdigest()==mod['sha256'], mod
    paths.append(p)
paths.append(audit)
standalone_audit=sources/'StandaloneAudit.lean'
standalone_audit.write_text("import StandalonePositive\n#print axioms OMA.solution\n#print axioms OMA.R_oeis_a401119_R1_H4_R1.main\n")
paths.append(standalone_audit)
# Fresh, separate imports: each standalone file declares OMA.solution.
run_audit=sources/'StandaloneRunAudit.lean'
run_audit.write_text("import StandaloneRunGcd\n#print axioms OMA.solution\n")
paths.append(run_audit)
canonical_run_audit=sources/'CanonicalRunAudit.lean'
canonical_run_audit.write_text("import CanonicalRegisteredRunOrbit\n#print axioms MathFleet.W104.Mersenne.canonical_orbit_of_registered_run\n")
paths.append(canonical_run_audit)
env=os.environ.copy()
lookup=[str(Path(s).resolve()) for s in env.get('LEAN_PATH','').split(os.pathsep) if s]
env['LEAN_PATH']=os.pathsep.join([str(sources), *lookup])
for p in paths:
    proc=subprocess.run(['lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
        '-o',str(p.with_suffix('.olean')),str(p)],cwd=sources,env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (results/(p.stem+'.log')).write_text(proc.stdout)
    ok=proc.returncode==0 and 'sorryAx' not in proc.stdout
    if p in (run_audit,canonical_run_audit):
        hits=re.findall(r"^'[^'\n]+' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",proc.stdout,re.M)
        ok=ok and len(hits)==1 and all(x.strip() in {'propext','Classical.choice','Quot.sound'} for x in hits[0].split(',') if x.strip()) if hits else False
    print(f'{p.stem}: '+('accepted' if ok else 'FAILED'),flush=True)
    if not ok:
        print(proc.stdout,flush=True)
    records.append(dict(module=str(p.relative_to(sources)),sha256=sha256(p.read_bytes()).hexdigest(),
                        exit_code=proc.returncode,accepted=ok))
(results/'results.json').write_text(json.dumps(dict(modules=records,commit=os.environ['GITHUB_SHA'],
    toolchain=subprocess.check_output(['lean','--version'],text=True).strip()),indent=2)+'\n')
raise SystemExit(0 if all(r['accepted'] for r in records) else 1)
