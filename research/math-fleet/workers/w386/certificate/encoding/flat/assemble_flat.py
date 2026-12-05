"""Assemble the single registered proof file and run the unmodified repository admission gate."""
from pathlib import Path
from hashlib import sha1,sha256
import json,os,re,subprocess,sys
from render import HERE,TARGET
ROOT=HERE.parents[2];graph=HERE.parent/'opt-upstream';ground=HERE/'H3-c48-ground'
name=TARGET+'.R1.H3';pid= 'proofs/'+name+'.lean'
def read(p):return p.read_text()
def clean(text):
    raw='\n'.join(l for l in text.splitlines() if not l.startswith(('import ','#print ')))
    # The generator omits a comparison in a lookup with only one possible block.
    lines=[]
    for line in raw.splitlines():
        if re.match(r'private def \w+ \(q : Nat\) : Nat × Nat := ',line) and 'q' not in line.split(' := ',1)[1]:line=line.replace('(q : Nat)','(_q : Nat)',1)
        lines.append(line)
    return '\n'.join(lines).strip()+'\n'
def sl(s,a,b):return s[s.index(a):s.index(b)]
def assemble(width):
    work=HERE/f'H3-c48-flat{width}';parts={}
    full=read(HERE/'FiniteRules.lean')
    parts['geometry rules']=full[:full.index('namespace W93Rup')]
    parts['incompatible literals']='namespace W93Rup\n'+sl(full,'def Compatible','theorem compatible_seed')+'end W93Rup'
    bits=read(graph/'BitResolution.lean')
    parts['bit clause']=bits[:bits.index('theorem sat_top')]+'end W386Resolution'
    for nm,p in [('physical atoms',HERE/'PhysicalAtoms.lean'),('geometric soundness',HERE/'GeometrySound.lean'),('geometric data',HERE/'H3-c48-source-table.lean'),('all geometric hypotheses',ground/'GroundCompact.lean'),('reflection',graph/'lex-geometry/Symmetry.lean'),('lexicographic order',graph/'lex-geometry/LexClauses.lean'),('lexicographic model',graph/'lex-geometry/LexModel.lean'),('18 lexical hypotheses',graph/'lex-H3-c48/FixedLex.lean'),('unified basis',ground/'Basis.lean'),('counterexample',ground/'Connect.lean')]:parts[nm]=read(p)
    pools=read(HERE/'PoolRules.lean');parts['unit propagation']=pools[:pools.index('def pass :')]+'end W386Sweep'
    for nm,p in [('bounded replay',HERE/'OrderedPool.lean'),('bit meaning',ground/'SweepBridge.lean'),('learned clause table',work/'FlatLearned.lean'),('hint table',work/'FlatHints.lean'),('numeric definitions',work/'FlatBase.lean'),('all numeric checks',(work/'FlatCompact.lean') if (work/'FlatCompact.lean').exists() else (work/'FlatAll.lean'))]:parts[nm]=read(p)
    bridge=read(HERE.parent/'RegisteredBridge.lean')
    parts['canonical adapter']=sl(bridge,'namespace W386Bridge','theorem forParent')+bridge[bridge.index('theorem forCase3'):]
    parts['solution']='''theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  apply W386Bridge.forCase3
  apply W386Basis.finiteOutcome
  intro v sat
  apply W386Flat.unsat (W386SweepBridge.lit v) (W386SweepBridge.opposite v)
  intro j hj
  have h := sat j hj
  have same : W386Basis.base j = W386Geometry.maskOf (W386Flat.lits j) := by
    by_cases lo : j < 5576 <;> simp only [W386Basis.base,W386Flat.lits,lo,if_true,if_false]
  rw [same] at h
  simpa only [W386Flat.db,if_pos hj] using W386SweepBridge.holds h
'''
    vals={k:clean(v) for k,v in parts.items()}
    file=bridge.splitlines()[0]+'\nimport Mathlib\n\n'+'\n'.join(vals.values())
    out=work/'admission';(out/'proofs').mkdir(parents=True,exist_ok=True)
    dest=out/pid;dest.write_text(file)
    metrics=dict(path=pid,bytes=len(file.encode()),sha256=sha256(file.encode()).hexdigest(),parts={k:len(v.encode()) for k,v in vals.items()})
    (work/'physical.json').write_text(json.dumps(metrics,indent=2)+'\n')
    print('physical candidate',metrics['bytes'],metrics['sha256'],flush=True)
    return out
if __name__=='__main__':assemble(int(sys.argv[1]))
