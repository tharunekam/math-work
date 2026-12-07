"""Assemble the alternative stock source without modifying the W595 v1 working files."""
from pathlib import Path
import hashlib, importlib.util, json, re
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
MID=ROOT/'matching-three-midpoints'
spec=importlib.util.spec_from_file_location('h2_assembly',ROOT/'onefile/assemble_h2.py')
common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
files={}
for d in [ROOT/'low-src',ROOT/'onefile/parts',MID,MID/'lean-generated',ROOT/'vertex',HERE]:
    for path in d.glob('*.lean'):
        if path.name!='UniversalH3.lean':files[path.stem]=path.read_text()
ids=MID/'wide/synth-generated/StarSynthIds.lean'
assert hashlib.sha256(ids.read_bytes()).hexdigest()=='a57dd94eb4ccd6459622be208b66f5f0b7ca43786142fc9685f68dac7434d6b7'
files['StarSynthIds']=ids.read_text()
files['StarLinks']=re.sub(r'\bedge_bounds\b','matching_edge_bounds',files['StarLinks'])
def cut(s,begin,end):
    return s[:s.index(begin)]+s[s.index(end):]
base=files['StarBatch']; now=base.replace('import StarChartWords\n','')
now=cut(now,'def holes ','structure PackedChart')
now=cut(now,'def unpackChart','def checkColor')
now=cut(now,'def unionChart','def qFromColumns')
assert now[now.index('def qFromColumns'):] == base[base.index('def qFromColumns'):]
files['StarBatch']=now
s=files['StarBatchSound']
s=cut(s,'private theorem inCharts','theorem table_get')
files['StarBatchSound']=cut(s,'theorem top_at','theorem lower_raw_at')
s=files['StarWindows'];files['StarWindows']=s[:s.index('def topGuard')]+'end E19Star.Data\n'
files['VertexSolution']=files['VertexSolution'].replace('import StarFinalNumbers','import V2Final')
order=[];seen=set();external=[]
def visit(n):
    if n in seen:return
    seen.add(n)
    if n not in files:
        if n not in ('Init','Mathlib'):external.append(n)
        return
    for dep in re.findall(r'^(?:public )?import (\w[\w.]*)',files[n],re.M):visit(dep)
    order.append(n)
visit('VertexSolution')
lines=['import '+common.PARENT,'import Mathlib','import Mathlib.Data.List.Sort']
for d in external:
    if d!=common.PARENT:
        if not d.startswith('Mathlib'): raise ValueError('Missing dependency '+d)
        if 'import '+d not in lines:lines.append('import '+d)
lines+=['','/-!','# Eleven-coloring on eleven points','',
        'Deleting a point of minimum triple degree leaves one of the smaller classified',
        'packings and a matching in its uncovered pairs. The final extension is evaluated',
        'with 3,473 cyclic palette charts over 1,681 ten-point parents.','-/']
for n in order:lines+=['','/- '+n+' -/','section',common.module_body(files[n]),'end']
dest=HERE/'UniversalH3.lean'
dest.write_text('\n'.join(lines)+'\n')
digest=lambda s:hashlib.sha256(s.encode()).hexdigest()
manifest={'flat_sha256':hashlib.sha256(dest.read_bytes()).hexdigest(),'bytes':dest.stat().st_size,
         'modules':{n:digest(files[n]) for n in order},'v1_lower_checker_and_dependencies_sha256':digest(base[base.index('def qFromColumns'):]),'wide_id_sha256':hashlib.sha256(ids.read_bytes()).hexdigest()}
(HERE/'assembly.json').write_text(json.dumps(manifest,indent=2)+'\n')
assert dest.stat().st_size<=524288
print(dest,manifest['bytes'],manifest['flat_sha256'])
