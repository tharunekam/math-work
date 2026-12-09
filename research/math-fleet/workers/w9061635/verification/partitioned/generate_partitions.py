from pathlib import Path
import json,re,sys
p=Path(__file__).resolve().parent
tasks=json.loads((p/'partition-1400.json').read_text())
primes=json.loads(re.search(r'private def allowed : List ℕ := (\[.*?\])',(p/'Registered.lean').read_text())[1])

def declaration(n):
    i,k,a,num,children=tasks[n]
    header=f'theorem c{n} : ModularSearch.holds {i} {k} {a} := '
    if children is None:return header+'by decide +kernel\n'
    left,right=children
    return header+f'ModularSearch.branches {i} {k-1} {a} {primes[i]} rfl c{left} c{right}\n'

def build(out,chunk=None):
    if chunk is None:
        ids=range(len(tasks));imports=['Tree'];end='theorem complete : RecordSearch.reject RecordSearch.cap RecordSearch.allowed 24 1 = true :=\n  ModularSearch.sound _ _ _ _ c'+str(len(tasks)-1)+'\n'
    else:
        ids=chunk;older=[i for i in ids if tasks[i][4] is not None for j in tasks[i][4] if j<ids[0]];imports=['Tree'];end=''
    out.write_text(''.join('import '+i+'\n' for i in imports)+'\nnamespace SearchPartitions\n\n'+''.join(declaration(i) for i in ids)+'\n'+end+'\nend SearchPartitions\n')
build(p/'FullPartition.lean'); build(p/'FirstSlice.lean',range(3))
print('full',len(tasks),(p/'FullPartition.lean').stat().st_size,'first',tasks[:3])
