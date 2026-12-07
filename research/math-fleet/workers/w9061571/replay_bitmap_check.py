"""Rebuild and replay the source-bound one-million bitmap equality with the pinned kernel."""
import argparse,hashlib,json,re,subprocess,tempfile,time
from pathlib import Path
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--source',type=Path,default=Path(__file__).resolve().parent/'certificate/proofs/oeis-a262982.R2.H1.lean')
    p.add_argument('--receipt',required=True,type=Path)
    a=p.parse_args();s=a.source.read_text()
    text='prelude\nimport Init.Data.Nat.Bitwise.Basic\nimport Init.Data.Nat.Gcd\nimport Init.Data.List.Basic\nimport Init.TacticsExtra\nimport Init.Omega\n'
    text+=s[s.index('noncomputable def cop'):s.index('private theorem cop_succ')]
    text+=s[s.index('noncomputable def orSh'):s.index('private theorem orSh_cons')]
    numeric=s[s.index('def ys0'):s.index('/-- After step')]
    numeric=re.sub(r'private theorem SHIFTS_eq.*?\n\n','',numeric,flags=re.S)
    text=(text+numeric).replace('ℕ','Nat')
    text=re.sub(r'private theorem shifts\d+_eq[^\n]*\n','',text)
    text=text.replace('private theorem YS_pos : ∀ y ∈ YS, 0 < y := by decide +kernel','')
    with tempfile.TemporaryDirectory(dir=a.receipt.parent,prefix='kernel-bitmap-')as d:
        f=Path(d)/'Bitmap.lean';f.write_text(text)
        t=time.monotonic();r=subprocess.run([a.lean.resolve(),f],capture_output=True)
        data={'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'check_sha256':hashlib.sha256(text.encode()).hexdigest(),'lean':subprocess.check_output([a.lean.resolve(),'--version'],text=True).strip(),'returncode':r.returncode,'stdout':r.stdout.decode(),'stderr':r.stderr.decode(),'seconds':time.monotonic()-t}
    a.receipt.write_text(json.dumps(data,indent=2)+'\n')
    if r.returncode or r.stdout or r.stderr:raise SystemExit(data)
    print('Exact bitmap kernel equality passed')
if __name__=='__main__':main()
