"""Reproduce W125's exact H2 specialization against the accepted H1 source."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

UPSTREAM = 'bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5'
INPUT_ROOT = Path('research/math-fleet/workers/w125/runs/a087597/catalogue-inputs')
HASHES = {
    'statements/oeis-a087597.lean': 'e2243da71d74f9d226d6259c76ccd6c236c9097fdce10708809a3e718b75855c',
    'proofs/oeis-a087597.R1.H1.lean': 'd9eb4e771478516b164127a40da09aea1e593a9abcb09ce32db455f4a11fd3d4',
    'reductions/oeis-a087597.R1.lean': 'bcc69fad1b6ec1cf7ce35b00098c6cc48e1f6e9f8035032e196a4a8409a8d6e0',
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    packet = Path(__file__).resolve().parent
    formal, results = map(lambda s:Path(s).resolve(), sys.argv[1:])
    src = results/'canonical'; src.mkdir(exist_ok=True)
    for filename, expected in HASHES.items():
        path=src/Path(filename).name
        # Archives are byte-for-byte snapshots of the upstream revision above.
        # A sparse worktree may omit them on disk; git show reads the same blob.
        local = packet.parent / 'catalogue-inputs' / filename
        if local.exists():
            data = local.read_bytes()
        else:
            git_path = (INPUT_ROOT / filename).as_posix()
            data = subprocess.check_output(['git','-C',str(packet),'show','HEAD:'+git_path])
        path.write_bytes(data)
        assert digest(path)==expected, filename
    subprocess.run([sys.executable,'-I',str(packet/'build_canonical.py'),str(src/'oeis-a087597.R1.H1.lean'),str(formal/'BoundH2.lean')],check=True)
    subprocess.run([sys.executable,'-I',str(packet/'verify_h2_binding.py'),str(src/'oeis-a087597.R1.lean'),str(src/'oeis-a087597.R1.H1.lean')],check=True)
    (formal/'OMAStatements').mkdir(exist_ok=True)
    shutil.copyfile(src/'oeis-a087597.lean',formal/'OMAStatements/S_oeis_a087597.lean')
    for module in ['ConstantUpper','CanonicalDescent']:
        shutil.copyfile(packet/(module+'.lean'),formal/(module+'.lean'))

    # Generate a proposition directly from the pinned H2 declaration and use
    # the checked component theorem to compare it against the actual upstream
    # constant. This also verifies the quantifier order and full sample data.
    red=(src/'oeis-a087597.R1.lean').read_text()
    h2='def H2 : Prop :='+red.split('def H2 : Prop :=',1)[1].split('theorem main : H1 → H2',1)[0]
    marker='u.length = v.length ∧\n    ∃ i di j dj'
    assert h2.count(marker)==1
    strict=h2.replace('def H2 : Prop :=','def H2Nonconstant : Prop :=').replace(marker,'u.length = v.length ∧\n    v ≠ List.replicate u.length b ∧\n    ∃ i di j dj')
    proof='''import OMAReductions.R_oeis_a087597_R1
import BoundH2

namespace A087597BlockWords
open OMA.S_oeis_a087597

'''+strict+'''
theorem canonical_h2_iff_nonconstant : OMA.R_oeis_a087597_R1.H2 ↔ H2Nonconstant := by
  constructor
  · rintro ⟨lo,u,mid,v,hi,a,b,htop,hw,i,di,j,dj,hdi,hdj,samples⟩
    refine ⟨lo,u,mid,v,hi,a,b,htop,hw,?_,i,di,j,dj,hdi,hdj,samples⟩
    intro hv
    subst v
    exact no_constant_upper_data lo u mid hi a b htop i di j dj hdj samples
  · rintro ⟨lo,u,mid,v,hi,a,b,htop,hw,_,i,di,j,dj,hdi,hdj,samples⟩
    exact ⟨lo,u,mid,v,hi,a,b,htop,hw,i,di,j,dj,hdi,hdj,samples⟩

#print axioms canonical_h2_iff_nonconstant
end A087597BlockWords
'''
    (formal/'ExactH2.lean').write_text(proof)
    (formal/'OMAReductions').mkdir(exist_ok=True)
    shutil.copyfile(src/'oeis-a087597.R1.lean',formal/'OMAReductions/R_oeis_a087597_R1.lean')
    (results/'upstream-commit.txt').write_text(UPSTREAM+'\n')
    metadata=[]
    for module in ['OMAStatements/S_oeis_a087597','ConstantUpper','CanonicalDescent','BoundH2','OMAReductions/R_oeis_a087597_R1','ExactH2']:
        source=formal/(module+'.lean'); olean=Path('.lake/build/lib/lean')/(module+'.olean'); (formal/olean.parent).mkdir(parents=True,exist_ok=True)
        if not module.startswith('OMAStatements/'):
            if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source.read_text()):
                raise ValueError('Forbidden proof escape in '+module)
        cmd=['lake','env','lean','-j2','-o',str(olean),module+'.lean']
        proc=subprocess.run(cmd,cwd=formal,capture_output=True,text=True)
        log=proc.stdout+proc.stderr
        (results/(Path(module).name+'.log')).write_text(log)
        print(log,flush=True)
        metadata.append({'module':module,'source_sha256':digest(source),'command':cmd,'exit_code':proc.returncode})
        (results/'compile.json').write_text(json.dumps(metadata,indent=2)+'\n')
        if proc.returncode: raise SystemExit(proc.returncode)
        if not module.startswith('OMAStatements/'):
            if 'warning:' in log or 'error:' in log: raise ValueError('Unexpected warning in '+module)
            for ax in re.findall(r'depends on axioms: \[([^\]]*)\]',log):
                if not set(ax.split(', ')) <= {'propext','Quot.sound','Classical.choice'}: raise ValueError(ax)
    if "'A087597BlockWords.canonical_h2_iff_nonconstant' depends on axioms:" not in log:
        raise ValueError('Final theorem missing from audited output')

if __name__ == '__main__':
    main()
