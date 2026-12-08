"""Assemble a guarded arithmetic cache against the original registered preparation and cofactor functions."""
from canonical_fields import bind_registered_fields
from pathlib import Path
import hashlib,json
import build_word_candidate as word
from assemble_sparse_tree import base,bare,prepare_core,tree,paired_numeral,remove_audits
root=base.ROOT
old=next((root/'fastest/proofs').glob('*.lean')).read_text()
cache=old[old.index('private def parameters :'):old.index('private def fastDeadAt')]
# Only these first five pivots occur in the inherited tree. Unlisted inputs use the original definitions.
start=cache.index('private def pairRowOK')
end=cache.index('private def sourceChoices',start)
left=cache[:start];guard=cache[start:end];right=cache[end:]
left+='private def cachedOwners : List Nat := [2,3,23,11,13]\n\n'
guard=guard.replace('pivotOwners','cachedOwners')
a=guard.index('set_option maxRecDepth',guard.index('private theorem pairRow_pass_13')+1)
b=guard.index('private theorem pairRow_pass (p',a)
guard=guard[:a]+guard[b:]
# The old complete sum-of-cases proof is replaced by precisely the certified owners.
import re
guard=re.sub(r'rcases hp with rfl(?:\s*\|\s*rfl)+','rcases hp with rfl | rfl | rfl | rfl | rfl',guard)
guard=re.sub(r'  · exact pairRow_pass_(?:5|7|17|19|29|31)\n','',guard)
cache=left+guard+right
x=word.x
x=x.replace('  candidateMask remainingChoices', '  tablesFor divisorChoices remainingGap candidateMask remainingChoices')
at=x.index('private def cofactorWord')
x=x[:at]+cache+(root/'QuickOwnerArithmetic.fragment').read_text()+'\n'+x[at:]
a=x.index('private def cofactorWord');b=x.index('private def wordCandidate',a)
x=x[:a]+x[a:b].replace('knownPart s p*u','quickKnown N s p*u').replace('testsAt N s p','quickTests N s p')+x[b:]
x=x.replace('if p.1 ∈ Owner36OrbitWords.owners ∧ anchorPeriod p.1=Owner36OrbitWords.period47 p.1 then','if p.1 ∈ Owner36OrbitWords.owners then')
x=x.replace('obtain ⟨owner,periodEq⟩ := known','have owner := known\n    have periodEq := originalPeriod owner')
x=x.replace('simp only [cofactorWord,hr]','simp only [cofactorWord,quickKnown_eq,quickTests_eq,hr]')
a=x.index('private def sparsePivot ');b=x.index('private theorem sparsePivot_sound',a)
x=x[:a]+x[a:b].replace('remainingChoices N s p.2 rem','quickChoices N s p.2 rem').replace('(knownPart s p) (testsAt N s p)','(quickKnown N s p) (quickTests N s p)')+x[b:]
x=x.replace('  unfold sparsePivot\n  split','  unfold sparsePivot\n  simp only [quickChoices_eq,quickKnown_eq,quickTests_eq]\n  split')
test=word.imports+base.arithmetic_declarations()+bare(prepare_core()+word.wordsrc+word.struct+x[:x.index('private def projected (')]+'end AnchorCertificate\nend A325480Modular\n')
test+='\nnamespace A325480Modular.AnchorCertificate\n#print axioms sparsePivots_sound\nend A325480Modular.AnchorCertificate\n'
(root/'Owner36CachedWordsTrueAPI.lean').write_text(test)
tail,_=base.owner_blocks(base.read_rows())
prefix='span 36 23 '+base.REM
key='namespace A325480Modular.AnchorCertificate\n'
tail=tail.replace(prefix+' ','Covers36 ').replace(key,key+'private abbrev Covers36 := '+prefix+'\n\n',1)
source=bind_registered_fields(remove_audits(base.source_files()[0]+prepare_core()+word.wordsrc+(root/'SparseDictionary.fragment').read_text()+word.struct+x+tree()+'\n'+tail))
out=root/'cached-words/proofs'/(base.TARGET+'.lean');out.parent.mkdir(parents=True,exist_ok=True);out.write_text(source)
result=dict(bytes=out.stat().st_size,sha256=hashlib.sha256(out.read_bytes()).hexdigest(),api_sha256=hashlib.sha256(test.encode()).hexdigest())
(root/'cached-words/serialization.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)
