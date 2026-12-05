"""Prepare conventional positive-characteristic leaves from immutable W29 research receipts."""
import argparse
from pathlib import Path
import re
import runpy
import hashlib
from zipfile import ZipFile

ROOT = 'ProfiniteDomain.PrimeEndgame.prime_characteristic_domain_transfer'
CUT = 'ProfiniteDomain.PointBounds.exists_primitive_model_with_point_threshold'
PARENT = 'OMA.R_mo_361229_R1_H2_R1'
LEAF = 'mo-361229.R1.H2.R1.H'
PINS = {
 '47487400260':'dde8b1bda60c3a5d593494dac1cdc908a59fdb52967145f43296d5f54426fd15',
 '47488297784':'61ca9c7476feabcb06bb3e4bf8ff483994e60a72014cae565089d06801cde1fe',
 '47491769036':'eee02a1f32c4ae5907dabb0e941e0267d27cf1d544d0d4cf46f79eeddb3fb267',
}

def branch_source(src):
    src = src.replace('@[reducible] noncomputable def dlAlg','noncomputable abbrev dlAlg')
    src = src.replace('private theorem IntermediateField.coe_ringEquivOfMemIff',
                      '@[local simp] private theorem IntermediateField.coe_ringEquivOfMemIff')
    src = src.replace('= 0 := x.property\n          simp [AlgHom.toRingHom_eq_coe]',
                      '= 0 := x.property\n          change g (x : P ⊗[Ls] L) = 0\n          exact hx2')
    # Nested ported scopes restore their own elaboration defaults. These three
    # typeclass-intensive declarations need their limits on the declaration itself.
    expensive = ('theorem finite_separableClosure_kernel ',
                 'private theorem exists_mem_adjoin_of_separable_family',
                 'theorem exists_common_principal_open_of_hypersurface_model')
    lines = []
    for line in src.splitlines():
        if line.startswith(('import ', '#print ', 'attribute [local simp] IntermediateField.coe_ringEquivOfMemIff')):
            continue
        if line.startswith('set_option ') and ('backward.' in line or 'diagnostics ' in line or not line.endswith(' in')):
            continue
        local = re.fullmatch(r'attribute \[local instance\] (\S+)',line)
        if local:
            name=local[1]
            lines.append('noncomputable local instance : type_of% @'+name+' := @'+name)
            continue
        if line.startswith(expensive):
            lines.extend(('set_option maxHeartbeats 2000000 in',
                          'set_option synthInstance.maxHeartbeats 200000 in'))
        lines.append(line)
    # A single enclosing section preserves docstrings, attributes, and declaration headers.
    return '\n'.join(['set_option maxHeartbeats 2000000 in',
                      'set_option synthInstance.maxHeartbeats 200000 in','section',*lines,'end'])


def nonempty_scopes(source):
    frames=[[]]
    opening=re.compile(r'^(?:(?:noncomputable )?section|namespace)(?:\s|$)')
    closing=re.compile(r'^end(?:\s|$)')
    substantial=re.compile(r'^(?:@\[[^]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped|nonrec)\s+)*(?:def|abbrev|theorem|lemma|instance|class|structure|inductive|example)\b',re.M)
    for line in source.splitlines():
        if opening.match(line):
            frames.append([line])
        elif closing.match(line):
            frame=frames.pop()
            if substantial.search('\n'.join(frame)):
                frames[-1].extend([*frame,line])
        else:
            frames[-1].append(line)
    if len(frames)!=1:raise ValueError('Missing end of Lean scope')
    return '\n'.join(frames[0])+'\n'

def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('receipts',type=Path)
    args.add_argument('--run',type=Path,default=Path(__file__).resolve().parents[1])
    p=args.parse_args()
    tree=p.run/'reduction-candidate'
    paths={n:p.receipts/(n+'.zip') for n in PINS}
    for n,sha in PINS.items():
        if hashlib.sha256(paths[n].read_bytes()).hexdigest()!=sha:raise ValueError('Receipt mismatch: '+n)
    imports='import OMAReductions.R_mo_361229_R1_H2_R1\n'
    def write(i,src):
        q=tree/'proofs'/(LEAF+str(i)+'.lean')
        q.write_text(imports+src)
        print(q.name,q.stat().st_size)
    for i,n,tail in [(1,'47487400260','''  intro k K _ _ _ _ _ _ z hz
  exact ProfiniteDomain.PointBounds.exists_primitive_model_with_generic_plane k K hz'''),(2,'47488297784','''  intro k E _ _ _ n P hP p hind hparams hirr ε hε
  exact ProfiniteDomain.PointBounds.exists_monic_quotient_point_threshold_of_generic_plane P hP p hind hparams hirr hε''')]:
        with ZipFile(paths[n]) as z: body=branch_source(z.read('probe.lean').decode())
        write(i,body+'\n\ntheorem OMA.solution : '+PARENT+'.H'+str(i)+' := by\n'+tail+'\n')
    lib=runpy.run_path(str(p.run/'engineering/prune_affine_source.py'))
    with ZipFile(paths['47491769036']) as z:graph,sources=lib['extract'](z)
    live=set();pending=[ROOT]
    while pending:
        name=pending.pop()
        if name==CUT or name in live:continue
        live.add(name);pending.extend(graph[name]['dependencies'])
    ranges,missing=lib['group_ranges'](graph,live)
    if missing:raise ValueError('Missing Lean source positions: '+str(missing))
    prop=(tree/'reductions/mo-361229.R1.H2.R1.lean').read_text().split('def H3 : Prop := (',1)[1].split(') →\n  ∀ (p : ℕ)',1)[0]
    sections=['\n-- Portions adapted from AxiomMath/Stacks at 012108f61d7f92a6ffc35ec3f263b6da5d438125 (Apache-2.0).\nnamespace ProfiniteDomain.Registration\nopen Polynomial\nabbrev ModelEstimate : Prop := '+prop+'\nend ProfiniteDomain.Registration\n']
    for mod,orig in sources.items():
        if not any(graph[n]['module']==mod for n in live):continue
        body=lib['prune_module'](orig,ranges[mod],live,False)[0]
        body=nonempty_scopes(body)
        for name in ('exists_affine_point_threshold_of_transcendental','geometric_affine_point_threshold','prime_characteristic_domain_transfer'):
            body=body.replace('theorem '+name+'\n','theorem '+name+'\n    (modelEstimate : ProfiniteDomain.Registration.ModelEstimate)\n')
        body=body.replace('exists_primitive_model_with_point_threshold k K hz','modelEstimate k K hz')
        body=body.replace('exists_affine_point_threshold_of_transcendental k K A hz','exists_affine_point_threshold_of_transcendental modelEstimate k K A hz')
        body=body.replace('PointBounds.geometric_affine_point_threshold E B n','PointBounds.geometric_affine_point_threshold modelEstimate E B n')
        sections.append('section\n'+branch_source(body)+'\nend\n')
    write(3,'\n'.join(sections)+'''
theorem OMA.solution : OMA.R_mo_361229_R1_H2_R1.H3 := by
  intro modelEstimate p _ R S _ _ _ _ hR _ e
  have hS := ProfiniteDomain.PrimeEndgame.prime_characteristic_domain_transfer modelEstimate p R S e hR
  exact ((OMA.R_mo_361229_R1.isDomain_iff_reduced_one_component S).mp hS).2
''')
if __name__=='__main__':main()
