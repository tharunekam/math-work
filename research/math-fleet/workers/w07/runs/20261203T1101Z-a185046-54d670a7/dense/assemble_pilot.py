"""Freeze all three proof lanes around one 65,536-bit maximal-work block."""
from pathlib import Path
from hashlib import sha256
import json
out = Path(__file__).resolve().parent
parts = [out/'DenseData.part',out/'DenseCore.part',out.parent/'symbolic'/'SieveSound.part',
         out/'DenseFacts.part',out.parent/'lucas'/'Pilot.lean']
sections = ['import OMAReductions.R_oeis_a185046_R2']
input_hashes = {}
for file in parts:
    content = file.read_text()
    input_hashes[str(file.relative_to(out.parent))] = sha256(content.encode()).hexdigest()
    if file.name=='Pilot.lean':
        assert content.startswith('import Mathlib\n')
        content = content[len('import Mathlib\n'):]
    sections.append(content)
    if file.name=='SieveSound.part': sections.append('#check A185046.from_blocks')
    if file.name=='DenseFacts.part': sections.append('#check A185046.cubeMask_sound')
sections.append('''#check A185Tail.mask

namespace A185046

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
set_option profiler true in
example : coveredBlock 0 (cubeMask 0 ||| A185Tail.mask 0 width) = true := by decide +kernel

end A185046
''')
probe = out/'CombinedPilot.lean'
probe.write_text('\n'.join(sections))
receipt = dict(source=probe.name,sha256=sha256(probe.read_bytes()).hexdigest(),bytes=probe.stat().st_size,inputs=input_hashes,
               scope='all generic proofs, four sparse data samples, one complete dense block at index 0 with authentic extra masks')
(out/'combined-inputs.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
