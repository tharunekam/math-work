"""Flatten the finite vertex atlas and semantic lemmas into the official single proof file."""
from pathlib import Path
import importlib.util
import re
import argparse
parser=argparse.ArgumentParser()
parser.add_argument("--scalar-columns",action="store_true")
args=parser.parse_args()
ROOT=Path(__file__).resolve().parent.parent
SPEC=importlib.util.spec_from_file_location('matching_assembler',ROOT/'onefile/assemble_h2.py')
assembler=importlib.util.module_from_spec(SPEC);SPEC.loader.exec_module(assembler)
star=ROOT/'matching-three-midpoints'
files={}
for d in [ROOT/'low-src',ROOT/'onefile/parts',star,star/'lean-generated',star/'synth-generated',ROOT/'vertex']:
    for p in d.glob('*.lean'):
        files[p.stem]=p.read_text()
# Reconstruct witnesses deterministically, then retain the same independently checked predicates.
batch=files['StarBatch'].replace('import StarGate','import StarGate\nimport StarFastGate').replace('import StarChartWords','import StarSynth\nimport StarSynthIds')
batch=batch[:batch.index('def armMasks')]+batch[batch.index('structure PackedChart'):]
batch=batch[:batch.index('def unpackChart')]+(star/'SynthChartsFor.lean.inc').read_text()+'\n'+batch[batch.index('def checkColor'):]
batch=batch.replace('let eligible := eligibleWord col', 'let eligible := E19Star.Fast.fastEligibleWord col')
batch=batch.replace('def holes (B : State) : List Nat := (List.range 45).filter (fitsEdge 10 B)', 'def holes (B : State) : List Nat := E19Star.Fast.holes B')
files['StarBatch']=batch
files['StarBatchSound']=files['StarBatchSound'].replace('[topChecker,','[topChecker, E19Star.Fast.fastEligibleWord_eq,').replace('[lowerChecker,','[lowerChecker, E19Star.Fast.fastEligibleWord_eq,')
if not args.scalar_columns:
    files['StarAllChecks']=files['StarAllChecks'].replace('import StarColumns','import StarStructuralColumns')
seen=set();order=[];extern=[]
def visit(n):
    if n in seen:return
    seen.add(n)
    if n not in files:
        if n not in ['Init','Mathlib'] and n not in extern:extern.append(n)
        return
    for k in re.findall(r'^(?:public )?import (\w[\w.]*)',files[n],re.M):visit(k)
    order.append(n)
visit('VertexSolution')
lines=['import '+assembler.PARENT,'import Mathlib','import Mathlib.Data.List.Sort']
for n in extern:
    if n!=assembler.PARENT and n.startswith('Mathlib') and 'import '+n not in lines:lines.append('import '+n)
    elif n!=assembler.PARENT and not n.startswith('Mathlib'):raise ValueError(n)
lines+=['','/-!','# Eleven-coloring linear families of pairs and triples on eleven points','',
'Delete a point of minimum triple degree. Its removed triples give a matching in the',
'leave of the smaller packing. Certified point permutations cover the admissible',
'extensions through ten points; an explicit cyclic palette colors each qualifying',
'eleventh-point extension. The finite calculation covers 1,681 ten-point representatives',
'and 162,658 admissible last-vertex links, using 7,885 checked palettes.',
'-/']
for n in order:
    lines+=['','/- '+n+' -/','section',assembler.module_body(files[n]),'end']
dest=ROOT/'vertex'/'UniversalH3.lean'
dest.write_text('\n'.join(lines)+'\n')
print(f'{len(order)} modules, {dest.stat().st_size} bytes')
print(' '.join(order))
