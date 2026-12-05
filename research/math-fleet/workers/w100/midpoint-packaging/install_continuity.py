"""Install the previously published explicit residual continuity proof after the catalog port."""
import subprocess
from pathlib import Path
import sys

source, patch = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
changes = patch.read_text()
initial = '-    fourthDirichlet secondJetVelocity thirdJetVelocity fourthJetVelocity\n'
if changes.count(initial) != 1:
    raise ValueError('Expected the original W100 residual proof')
changes = changes.replace(initial,initial[:-1]+' K\n')
subprocess.run(['git','apply','--check','--unsafe-paths','-'],cwd=source,input=changes,text=True,check=True)
subprocess.run(['git','apply','--unsafe-paths','-'],cwd=source,input=changes,text=True,check=True)
