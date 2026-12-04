"""Emit a checkable finite inductive invariant. The generator is untrusted."""
from pathlib import Path
from negative_pattern_dfa import FOUR, analyze

out=Path(__file__).resolve().parents[2]/'lean-verifier/scratch-modules'
rows=[]
record=analyze(FOUR,maxima=True,emit_rows=rows)
assert not record['triangle']
def ns(xs): return '#['+','.join(map(str,xs))+']'
lines=['import W19AddressCertificate','', 'namespace W19FourRunCertificate',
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
lines+=['def row (i : Nat) : Row :=','  match i / 60 with']
for i,b in enumerate(parts):
    lines.append('  | '+str(i)+' => '+b+'.getD (i%60) (0,#[])')
lines+=['  | _ => (0,#[])','',
        'abbrev N : Nat := '+str(len(rows)),
        'def blockOK (b : Nat) : Bool := (List.range 60).all (fun j =>',
        '  if 60*b+j < N then indexRowOK 12 N goal steps row (60*b+j) else true)','']
for i in range(len(parts)):
    lines.append('private theorem ok'+str(i)+' : blockOK '+str(i)+' = true := by decide')
lines+=['','private theorem everyBlock : (b : Nat) → b < '+str(len(parts))+' → blockOK b = true']
for i in range(len(parts)):
    lines.append('  | '+str(i)+', _ => ok'+str(i))
lines+=['  | n+'+str(len(parts))+', h => by omega','',
        'theorem checked (i : Nat) (hi : i < N) : indexRowOK 12 N goal steps row i = true := by',
        '  have hblock : i/60 < '+str(len(parts))+' := by unfold N at hi; omega',
        '  have hloc : i%60 < 60 := Nat.mod_lt _ (by decide)',
        '  have hh := List.all_eq_true.mp (everyBlock _ hblock) (i%60) (List.mem_range.mpr hloc)',
        '  have hrec : 60*(i/60)+i%60 = i := by omega',
        '  simpa only [hrec,hi,if_true] using hh','',
        'theorem initial : (row 0).1 = 0 := by decide','',
        '/-- No finite common stream is accepted by every pair projection for this',
        'concrete 21-run maximum pattern. No ordinal unavoidability is asserted. -/',
        'theorem no_accepting_stream (w : List Nat) (hw : ∀ a ∈ w, a < 12) :',
        '    drive steps 0 w ≠ some goal := by',
        '  simpa only [initial] using drive_safe_indexed checked (i:=0) (by decide) w hw',
        '', 'end W19FourRunCertificate','']
(out/'W19FourRunCertificate.lean').write_text('\n'.join(lines))
(out/'W19FourRunCertificateAudit.lean').write_text('import W19FourRunCertificate\n'+
    ''.join('#print axioms W19FourRunCertificate.'+s+'\n' for s in ('checked','initial','no_accepting_stream')))
print(len(rows),'states;',record['labeled_transitions'],'legal labeled transitions;',len(parts),'blocks')
