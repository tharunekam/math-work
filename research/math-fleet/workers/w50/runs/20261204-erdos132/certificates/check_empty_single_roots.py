"""Prove that each indicated six-site root forces an obstruction under every possible seventh profile."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys

CERTIFICATES = {
    1445: [58,53,60,54,57,29,52,43,27],
    5323: [51,60,53,57,54,58,15,52,56],
}


def proofs(root, parent):
    statement = f'Forbidden (graph (extensions false (codes ({root} : Id)) 0 y.val 0))'
    conditional = f'''module
public import ProjectionNumeric{root}
public import ProjectionFinish
public section
namespace Erdos132.Coverage.EmptyRoot{root}
open Catalogue TriangleJoin ProjectionCell ProjectionCovered ProjectionFinish
variable [hc : ProjectionLight.R{root}.Cert]
include hc
theorem all_seven (y : Profile) : {statement} := by
  have eq : codes ({root} : Id) = {parent} := by decide
  rw [eq]
  rcases ProjectionNumeric.R{root}.singles y with listed | forbidden
  · exact (List.not_mem_nil listed).elim
  · exact forbidden
theorem classify_root (t : Triple) : Classified (ambient (codes ({root} : Id)) t) :=
  of_forbidden (lift_forbidden (all_seven t.x) (embed_x _ t))
end Erdos132.Coverage.EmptyRoot{root}
#print axioms Erdos132.Coverage.EmptyRoot{root}.all_seven
#print axioms Erdos132.Coverage.EmptyRoot{root}.classify_root
'''
    bound = f'''module
public import EmptyRoot{root}
import ProjectionLightDischarge{root}
public section
namespace Erdos132.Coverage.EmptyRoot{root}Bound
open Catalogue TriangleJoin ProjectionCell ProjectionCovered ProjectionFinish
theorem all_seven (y : Profile) : {statement} := by
  letI : ProjectionLight.R{root}.Cert := ProjectionLight.R{root}.verified
  exact EmptyRoot{root}.all_seven y
theorem classify_root (t : Triple) : Classified (ambient (codes ({root} : Id)) t) := by
  letI : ProjectionLight.R{root}.Cert := ProjectionLight.R{root}.verified
  exact EmptyRoot{root}.classify_root t
end Erdos132.Coverage.EmptyRoot{root}Bound
#print axioms Erdos132.Coverage.EmptyRoot{root}Bound.all_seven
#print axioms Erdos132.Coverage.EmptyRoot{root}Bound.classify_root
'''
    return conditional, bound


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('support',type=Path)
    p.add_argument('geometry',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args();src=Path(__file__).resolve().parent
    support=a.support.resolve();geometry=a.geometry.resolve();output=a.output.resolve()
    output.mkdir(parents=True,exist_ok=True)
    model=[r.split() for r in (src/'models.tsv').read_text().splitlines()]
    hashes={}
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:raise RuntimeError(version)
    print(version,flush=True)
    for root,subsets in CERTIFICATES.items():
        out=output/str(root);out.mkdir(parents=True,exist_ok=True)
        record='S '+str(root)+' '+' '.join(map(str,subsets))+'\n'
        proof=out/'single-row.tsv.xz'
        with lzma.open(proof,'wt') as f:f.write(record)
        if model[root][0]!=str(root) or model[root][2]!='6':raise ValueError('wrong six-site catalogue entry')
        parent=sum(int(c)<<(2*i) for i,c in enumerate(model[root][3]))
        subprocess.run([sys.executable,str(src/'run_numeric_projection.py'),'check',str(out),
                        '--support',str(support),'--cover',str(proof),'--first',str(root),'--last',str(root)],check=True)
        conditional,bound=proofs(root,parent)
        (out/f'EmptyRoot{root}.lean').write_text(conditional)
        (out/f'EmptyRoot{root}Bound.lean').write_text(bound)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,geometry,support])))
        for n in (f'EmptyRoot{root}',f'ProjectionLightDischarge{root}',f'EmptyRoot{root}Bound'):
            source=out/(n+'.lean');log=out/(n+'.log')
            cmd=['lean','-j1','-o',n+'.olean',n+'.lean']
            print('+',' '.join(cmd),flush=True)
            print(hashlib.sha256(source.read_bytes()).hexdigest(),source.name,flush=True)
            proc=subprocess.run(cmd,cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log.write_text(proc.stdout);print(proc.stdout,end='',flush=True);proc.check_returncode()
            subprocess.run([sys.executable,str(src.parent/'checks/audit_lean_log.py'),str(source),str(log)],check=True)
        hashes[str(root)]={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(out.glob('*.lean'))}
    (output/'source-sha256.json').write_text(json.dumps(hashes,indent=2)+'\n')
    print('Both catalogued six-site patterns force a certified obstruction on every seventh-site profile; exit status 0',flush=True)


if __name__=='__main__':main()
