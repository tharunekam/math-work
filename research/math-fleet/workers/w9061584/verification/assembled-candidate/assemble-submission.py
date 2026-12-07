from pathlib import Path
import re
import sys

formal = Path(sys.argv[1])
numeric = Path(sys.argv[2])
output = Path(sys.argv[3])
parent = 'OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1'
seen = set()
parts = []
imports = set()

def collect(mod):
    if mod in seen:
        return
    seen.add(mod)
    path = Path(*mod.split('.')).with_suffix('.lean')
    src = (numeric / path if mod in {'W9061584.Shard','W9061584.ShardData','W9061584.ShardNumerics'} else formal / path)
    text = src.read_text()
    body = []
    for line in text.splitlines():
        if not line.startswith('import '):
            body.append(line)
            continue
        dep = line.split()[1]
        if dep.startswith('Mathlib'):
            imports.add(dep)
        else:
            collect(dep)
    text = '\n'.join(body).strip()
    option = re.compile(r'(?m)^set_option (?:maxRecDepth|maxHeartbeats|synthInstance\.\w+) \d+[ \t]*$')
    opts = list(dict.fromkeys(x.rstrip()+' in' for x in option.findall(text)))
    if opts:
        text = option.sub('',text)
        decl = re.compile(r'(?m)^((?:/--(?:(?!-/)[\s\S])*-/\n)?(?:(?:private|protected|noncomputable|unsafe|partial) )*(?:theorem|lemma|def|abbrev|inductive|structure)\b)')
        text = decl.sub(lambda m:'\n'.join(opts)+'\n'+m[1],text)
    parts.append('section\n'+text+'\nend')

for m in ['W9061584.RootCase', 'W9061584.BranchSound', 'W9061584.ShardNumerics']:
    collect(m)

doc = '''/-!
# Thirteen excesses for a primitive abundant integer with ten odd prime factors

If a prefix contains one of the listed divisor witnesses, removing its excess from the
proper divisors gives a pseudoperfect representation. Otherwise the remaining ordered
prime powers must satisfy the multiplicative divisor-sum equation. The finite verifier
uses the primitive-deficiency bound, increasing prime lower bounds and exact cofactor
congruences. The final declarations check the finite table and every numeric case in
the kernel. The sorted factorization setup follows the accepted parent reduction.
-/'''
solution = '''open W9061584.Search in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1.H1 := by
  intro n bound odd abundant primitive card exp noFive excess
  exact canonical_case (fun _ hp _ before pos => primeAt_barrier hp before pos)
    (@branch_hit) (fun _ lo hi => Cuts.exhaustion lo hi)
    ⟨bound,abundant,primitive⟩ odd card exp noFive excess
'''
header = 'import '+parent+'\n'+'\n'.join('import '+n for n in sorted(imports))
output.write_text(header+'\n\n'+doc+'\n\n'+'\n\n'.join(parts)+'\n\n'+solution)
print(len(seen),'modules',len(output.read_bytes()),'bytes')
