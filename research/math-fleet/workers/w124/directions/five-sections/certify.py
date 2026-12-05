"""Generate one standalone Lean proof binding all section and ambient theorems."""
from pathlib import Path
import argparse, tempfile
import sections_lean, kernel_pairs

def generate(model,output):
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        x=Path(tmp)/'sections';y=Path(tmp)/'pairs'
        sections_lean.gen(model,x);kernel_pairs.gen(model,y)
        src=x.read_text()+y.read_text().split('import Std\n',1)[1]+"""
namespace MO460505.CertifiedSections

theorem sameAmbient : SignedPlanes.ambient = AmbientPairs.ambient := by decide +kernel

theorem noAmbientPairTwice :
    (SignedPlanes.ambient.flatMap AmbientPairs.codes).Nodup := by
  rw [sameAmbient]
  exact AmbientPairs.noRepeatedPair

theorem allAmbientLinesWellFormed :
    SignedPlanes.ambient.all AmbientPairs.validLine = true := by
  rw [sameAmbient]
  exact AmbientPairs.wellFormed0

#print axioms sameAmbient
#print axioms noAmbientPairTwice
#print axioms allAmbientLinesWellFormed
end MO460505.CertifiedSections
"""
        output.write_text(src)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('model',type=Path);p.add_argument('dest',type=Path)
    a=p.parse_args();generate(a.model,a.dest)
