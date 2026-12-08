"""Bounded independently compilable verification shards for the unaltered registered width-36 step."""
from canonical_fields import bind_registered_fields
from pathlib import Path
from collections import defaultdict
import hashlib,json,re
import build_word_candidate as word
from assemble_sparse_tree import base,paired_numeral
root=base.ROOT;out=root/'registered-shards';out.mkdir(exist_ok=True)
sha=lambda x:hashlib.sha256(x.encode()).hexdigest()
remove_audits=word.remove_audits
# The numeric authenticator imports the same generic Oracle/Rejection declarations from their pure modules.
# The declarations below adapt those original values to the exact registered parent arithmetic.
core=word.prepare_core();tail=core[core.index('namespace A325480Modular'):]
early='namespace Owner36Mask\n'+(root/'OracleEarlyCover.fragment').read_text()+'\nend Owner36Mask\n'
pre='import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1\nimport Owner36InheritedAuthenticator\nimport Owner36OrbitFold\n\n'
scope='''
namespace A325480Modular.AnchorCertificate

def checkBlock (i lo hi code : Nat) : Bool :=
  checkSpan 36 23 [11,13,5,7,17,19,29,31] i lo hi code

def Covered (i lo hi : Nat) : Prop := span 36 23 [11,13,5,7,17,19,29,31] i lo hi

theorem block_of {i lo hi code : Nat} (h : checkBlock i lo hi code=true) : Covered i lo hi :=
  span_of h

theorem combineBlocks {i lo m hi : Nat} (left : Covered i lo m) (right : Covered i m hi) :
    Covered i lo hi := span_append left right

open private checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

theorem seed_of {i : Nat} (h : Covered i 0 71) : checkOwnerSeed 36 i = true :=
  finishSeed (by decide) h

end A325480Modular.AnchorCertificate
'''
coreName='Owner36RegisteredBlocks'
code=bind_registered_fields(remove_audits(pre+early+tail+word.struct+word.x+word.tree()+scope))
(out/(coreName+'.lean')).write_text(code)
rows=base.read_rows()
groups=json.loads((root/'inherited/groups.json').read_text())
manifest={'core':{'stem':coreName,'sha256':sha(code)},'seeds':{}}
def combine(ns):
    if len(ns)==1:return ns[0]
    k=len(ns)//2
    return f'(combineBlocks {combine(ns[:k])} {combine(ns[k:])})'
for i in range(25,35):
    grouped=[g for g in groups if g['seed']==i]
    entries=[];chunks=[];chunk=[];nn=0
    for g in grouped:
        if chunk and nn+g['nodes']>950:chunks.append(chunk);chunk=[];nn=0
        chunk.append(g);nn+=g['nodes']
    if chunk:chunks.append(chunk)
    for m,gs in enumerate(chunks):
        name=f'Owner36Checked{i}Part{m:02d}';seq=[f'import {coreName}','','namespace A325480Modular.AnchorCertificate'];sub=[]
        for g in gs:
            lo,hi=g['lo'],g['hi'];c=paired_numeral(''.join(rows[i,j]for j in range(lo,hi)))
            n=f'internal_{i}_{lo}_{hi}';sub.append(n)
            seq+=['set_option maxHeartbeats 0 in','set_option maxRecDepth 1000000 in',
                f'private theorem {n} : Covered {i} {lo} {hi} :=', f'  block_of (code := {c}) (by decide +kernel)','']
        claim=f'covered_{i}_{gs[0]["lo"]}_{gs[-1]["hi"]}'
        seq+=[f'theorem {claim} : Covered {i} {gs[0]["lo"]} {gs[-1]["hi"]} :=',f'  {combine(sub)}',f'#print axioms {claim}','end A325480Modular.AnchorCertificate','']
        s='\n'.join(seq);(out/(name+'.lean')).write_text(s)
        entries.append({'stem':name,'claim':claim,'lo':gs[0]['lo'],'hi':gs[-1]['hi'],'nodes':sum(g['nodes']for g in gs),'sha256':sha(s)})
    seed=f'Owner36CoveredSeed{i}';claim=f'checkedSeed{i}'
    s=''.join('import '+a['stem']+'\n'for a in entries)+'\nnamespace A325480Modular.AnchorCertificate\nopen private checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2\n'
    s+=f'theorem {claim} : checkOwnerSeed 36 {i} = true :=\n  seed_of {combine([x["claim"] for x in entries])}\n#print axioms {claim}\nend A325480Modular.AnchorCertificate\n'
    (out/(seed+'.lean')).write_text(s)
    manifest['seeds'][str(i)]={'parts':entries,'final':{'stem':seed,'sha256':sha(s)}}
join=''.join(f'import Owner36CoveredSeed{i}\n'for i in range(25,35))+'\nopen A325480Modular.AnchorCertificate\n\ntheorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by\n  intro i hi lo\n  interval_cases i\n  exacts ['+', '.join(f'checkedSeed{i}'for i in range(25,35))+']\n#print axioms OMA.solution\n'
(out/'Owner36JoinedProof.lean').write_text(join)
manifest['join']={'stem':'Owner36JoinedProof','sha256':sha(join)}
manifest['single_file_sha256']=word.meta['sha256']
(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('parts',sum(len(g['parts'])for g in manifest['seeds'].values()),'nodes',sum(e['nodes']for g in manifest['seeds'].values()for e in g['parts']),'trusted registered parent',pre.splitlines()[0])
