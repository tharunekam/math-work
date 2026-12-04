"""Emit a checkable finite inductive invariant. The generator is untrusted."""
from pathlib import Path
from negative_pattern_dfa import FOUR, analyze

out=Path(__file__).resolve().parents[2]/'lean-verifier/scratch-modules'
rows=[]
record=analyze(FOUR,maxima=True,emit_rows=rows)
assert not record['triangle']
def ns(xs): return '#['+','.join(map(str,xs))+']'
lines=['import W19PatternAutomaton','', 'namespace W19FourRunCertificate',
       'open W19PatternAutomaton', 'set_option maxRecDepth 100000',
       'set_option maxHeartbeats 0', '', 'def pattern : Array Nat := '+ns(FOUR),
       'def steps := projectionStep pattern 4',
       'def goal : Nat := '+str((2*len(FOUR)+1)**3-1),'']
parts=[]
for offset in range(0,len(rows),60):
    name='block'+str(offset//60)
    parts.append(name)
    data=',\n'.join('  ('+str(k)+','+ns(v)+')' for k,v in rows[offset:offset+60])
    lines.append('private def '+name+' : Array Row := #[\n'+data+']\n')
lines+=['def rows : Array Row := '+' ++ '.join(parts),'',
        '/-- Every listed state avoids the accepting triple; each successful',
        'transition stays inside this same finite list. Kernel computation. -/',
        'theorem checked : Valid 12 goal steps rows = true := by decide','',
        'theorem initial : Invariant rows 0 := by',
        '  have h : 0 < rows.size := by decide',
        '  exact ⟨_, Array.getElem_mem h, (by decide : rows[0].1 = 0)⟩','',
        '/-- There is no (arbitrarily long) common stream accepted by all three',
        '21-run maximum-height projection automata. Symbols are 4*owner+(height-1).',
        'This is not an unavoidability or an ordinal Ramsey theorem. -/',
        'theorem no_accepting_stream (w : List Nat) (hw : ∀ a ∈ w, a < 12) :',
        '    drive steps 0 w ≠ some goal := drive_safe checked initial w hw',
        '', 'end W19FourRunCertificate','']
(out/'W19FourRunCertificate.lean').write_text('\n'.join(lines))
(out/'W19FourRunCertificateAudit.lean').write_text('import W19FourRunCertificate\n'+
    ''.join('#print axioms W19FourRunCertificate.'+s+'\n' for s in ('checked','initial','no_accepting_stream')))
print(len(rows),'states;',record['labeled_transitions'],'legal labeled transitions;',len(parts),'blocks')
