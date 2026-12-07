from pathlib import Path
import json,struct,sys
root=Path(sys.argv[1]);data=json.loads((root/'all.json').read_text())
for entry in data:
 mask=entry['mask'];b=(root/('shape'+str(mask)+'.u16')).read_bytes();words=struct.unpack('<'+'H'*(len(b)//2),b)
 packed=[]
 for i in range(0,len(words),24):
  z=1
  for w in reversed(words[i:i+24]):z=8192*z+w
  packed.append(hex(z))
 prefix=f'W117Shape{mask}'
 seed='['+','.join(map(str,entry['seed']))+']'
 splits=' | '.join('rfl' for _ in entry['seed'])
 src=f"""import Pure183

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {prefix}
open W117Pure183

def seed : List Nat := {seed}
private def data : List Nat := [{','.join(packed)}]
private theorem inside : ∀ x ∈ seed, x < 183 := by
  intro x hx
  simp only [seed, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with {splits} <;> decide
private theorem computation : visit 31 (assumeRed seed) data = some [] := by decide +kernel
theorem excluded : PatternExcluded seed := numeric_excludes seed inside data computation

end {prefix}
#print axioms {prefix}.excluded
"""
 (root/(f'Shape{mask}.lean')).write_text(src)
