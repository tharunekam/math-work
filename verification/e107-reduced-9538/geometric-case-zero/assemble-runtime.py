"""Bind the concrete row/rank check to the same candidate and measured resolution trace."""
from pathlib import Path
import json
import re
import sys
import hashlib
here=Path(__file__).resolve().parent
candidate=(Path(sys.argv[1]) if len(sys.argv)>1 else next((here.parents[1]/"e107-fixed/reduced-candidate/proofs").glob("*.lean"))).read_bytes()
assert hashlib.sha256(candidate).hexdigest()=="53e0f187ea17db7a6b65ea38e2ed19b54c9a15e13215ab4a6908ee603530a703"
mask=re.search(r'private def selectedMask : Nat := (0x[0-9a-f]+)',candidate.decode())[1]
trace=here.parent/'case0-explicit.json'
assert hashlib.sha256(trace.read_bytes()).hexdigest().startswith('25bf')
rows=[r for r in json.loads(trace.read_text())['resolution_chain'] if 'original_row' in r]
assert len(rows)==7
rows=[f"  ({r['original_row']},{r['id']},#[{','.join(str(2*abs(v)+int(v<0)) for v in r['clause'])}])" for r in rows]
template='''import E107FixedLeaves

private def rowSelection : Nat := MASK
private def references : List (Nat × Nat × Array Nat) := [
ROWS]

def main : IO Unit := do
  let raw := OMA.E107ReachCNF.raw
  let selected := E107VerifiedSelection.select rowSelection raw
  unless raw.size == 26849 && selected.size == 9538 do
    throw (IO.userError s!"unexpected database sizes {raw.size}, {selected.size}")
  for (original, rank, expected) in references do
    unless raw[original]? == some expected && selected[rank]? == some expected do
      throw (IO.userError s!"unexpected row {original} / {rank}")
    IO.println s!"row={original} selected={rank} raw={expected}"
'''
(here/'RuntimeRowIndices.lean').write_text(template.replace('MASK',mask).replace('ROWS',',\n'.join(rows)))
