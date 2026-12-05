"""Assemble one candidate for H1 using its own six signs, lex model, and exact canonical child."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path
Q=Path(__file__).resolve().parent;N=Q.parent/'native';O=Q/'whole';G=Q.parent/'opt-upstream';H=N/'H3-c48-ground'
sys.path.insert(0,str(N))
from assemble_flat import clean,sl
import compact_ground
from array_tables import convert
from render import TARGET
def main(width):
    mode='H1-f16';dir=O/(mode+'-flat'+str(width));meta=json.loads((dir/'manifest.json').read_text())
    geo=meta['geom'];n=meta['base'];ex=n-geo
    assert geo==5816 and ex==34
    ground=O/(mode+'-ground');ground.mkdir(exist_ok=True)
    base=(H/'GroundBase.lean').read_text().replace('((2,3,4),true),((11,12,13),true)','((2,3,4),false),((11,12,13),false)')
    (ground/'GroundBase.lean').write_text(base);shutil.copyfile(N/(mode+'-source-audit.json'),O/(mode+'-source-audit.json'))
    compact_ground.HERE=O;compact_ground.materialize(mode)
    def sizes(s):
        return re.sub(r'\b(?:5576|5594|18)\b',lambda m:str({'5576':geo,'5594':n,'18':ex}[m[0]]),s)
    parts={};full=(N/'FiniteRules.lean').read_text();part=full[:full.index('namespace W93Rup')]
    for a,b in [('theorem prefix3_intro','theorem packet_no_alternation'),('def fixedUnits :','inductive Rule where')]:
        part=part[:part.index(a)]+part[part.index(b):]
    parts['geometry rules']=re.sub(r'/- Combine this source.*?-/', '',part,flags=re.S)
    parts['incompatible literals']='namespace W93Rup\n'+sl(full,'def Compatible','theorem compatible_seed')+'end W93Rup'
    bits=(G/'BitResolution.lean').read_text();parts['bit clause']=bits[:bits.index('theorem sat_top')]+'end W386Resolution'
    for name,file in [('physical',N/'PhysicalAtoms.lean'),('geometry soundness',N/'GeometrySound.lean'),('geometric data',N/(mode+'-source-table.lean')),('geometric validity',ground/'GroundCompact.lean'),('reflection',G/'lex-geometry/Symmetry.lean'),('lex clauses',G/'lex-geometry/LexClauses.lean'),('lex model',G/'lex-geometry/LexModel.lean'),('fixed lexical constraints',G/('lex-'+mode)/'FixedLex.lean')]:
        parts[name]=file.read_text()
    parts['geometric data']=convert(parts['geometric data'])
    refl=parts['reflection'];parts['reflection']=refl[:refl.index('theorem representative (')]+refl[refl.index('theorem representative_of'):]
    parts['basis']=sizes((H/'Basis.lean').read_text())
    connect=sizes((H/'Connect.lean').read_text()).replace('ChildCounterexample true','ChildCounterexample false').replace('g 2 3 4 = true ∧ g 11 12 13 = true','g 2 3 4 = false ∧ g 11 12 13 = false')
    parts['counterexample']=connect
    pools=(N/'PoolRules.lean').read_text();parts['propagation']=pools[:pools.index('def pass :')]+'end W386Sweep'
    for name,file in [('replay',N/'OrderedPool.lean'),('meaning',H/'SweepBridge.lean'),('learned',dir/'FlatLearned.lean'),('hints',dir/'FlatHints.lean'),('numeric base',dir/'FlatBase.lean'),('checks',dir/'FlatCompact.lean')]:
        parts[name]=file.read_text()
    bridge=(Q.parent/'RegisteredBridge.lean').read_text()
    parts['adapter']=sl(bridge,'namespace W386Bridge','theorem forParent')+sl(bridge,'theorem forCase1','theorem forCase2')+'end W386Bridge\n'
    target='OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1'
    parts['solution']=f'''theorem OMA.solution : {target} := by
  apply W386Bridge.forCase1
  apply W386Basis.finiteOutcome
  intro v sat
  apply W386Flat.unsat (W386SweepBridge.lit v) (W386SweepBridge.opposite v)
  intro j hj
  have h := sat j hj
  have same : W386Basis.base j = W386Geometry.maskOf (W386Flat.lits j) := by
    by_cases lo : j < {geo} <;> simp only [W386Basis.base,W386Flat.lits,lo,if_true,if_false]
  rw [same] at h
  simpa only [W386Flat.db,if_pos hj] using W386SweepBridge.holds h
'''
    items={k:clean(v) for k,v in parts.items()}
    text=bridge.splitlines()[0]+'\nimport Mathlib\n\n'+'\n'.join(items.values())
    base=dir/'admission';path='proofs/'+TARGET+'.R1.H1.lean';dest=base/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(text)
    template=N/'H3-c48-flat8/admission'
    for name in ['data','tools','reductions']:
        if not (base/name).exists(): (base/name).symlink_to(template/name,target_is_directory=True)
    cmd=[sys.executable,'-I','tools/lint.py',path,'data/catalog.json']
    proc=subprocess.run(cmd,cwd=base,capture_output=True,text=True)
    report=dict(width=width,case='H1',target=target,registered_source='6ee7e934cee53abdc36a93a639a413d5b4a1d15b',size=len(text.encode()),source_sha256=hashlib.sha256(text.encode()).hexdigest(),parts={k:len(s.encode()) for k,s in items.items()},gate=proc.returncode,stdout=proc.stdout,stderr=proc.stderr)
    (dir/'exact-static.json').write_text(json.dumps(report,indent=2)+'\n')
    print(width,report['size'],proc.returncode,proc.stdout[-610:],flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
