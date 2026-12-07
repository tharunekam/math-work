/** Assemble a single submission against its registered ancestor. */
export function assemble(bound,orig,small,families,words,aux) {
  const limits='set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\n';
  const header=orig.split('\n').slice(0,4).join('\n')+'\nimport Mathlib.Data.Nat.Choose.Basic\n';
  const strip=s=>s.replace(/^import Std\n/,'').replace(/\/-![\s\S]*?-\//,'').replace(/^#print axioms [^\n]+\n/gm,'')
    .replace(/^set_option (maxHeartbeats|maxRecDepth) [0-9]+\n/gm,'')
    .replace(/^(?=(?:private )?theorem (?:cap\d+|checked\d+|catalogue_size)\b)/gm,limits);
  const middle=small.slice(small.indexOf('def mask (s :'),small.indexOf('private def even14Part000'));
  let logic=middle.slice(0,middle.indexOf('def catalogue :'))+
    'def shape := Portable23.covered\n\ndef Classified (s : Nat → Bool) := ∃ w, Known s 45 w ∧ shape w = true\n\n'+
    middle.slice(middle.indexOf('structure Profile where'));
  logic=logic.replace('exact ⟨w, of_decide_eq_true allowed, known⟩','exact ⟨w, known, allowed⟩')
    .replace('have total := count_append s 0 44 1','have total := Portable23.count_append s 0 44 1')
    .replace('have added := count_append (part s 0) 0 22 1','have added := Portable23.count_append (part s 0) 0 22 1');
  let offset=0;const leaves=[];
  for(const m of bound.matchAll(/^def rows(\d\d\d) := decode (\d+) /gm)){
    offset+=Number(m[2]);leaves.push({cut:words[offset-1],tree:'(.leaf rows'+m[1]+')',safe:'checked'+m[1]});}
  if(offset!==words.length)throw Error('wrong right population');
  function shelf(xs){if(xs.length===1)return xs[0];const i=Math.floor(xs.length/2),a=shelf(xs.slice(0,i)),b=shelf(xs.slice(i));
    return {cut:b.cut,tree:'(.fork '+a.cut+' '+a.tree+' '+b.tree+')',safe:'⟨'+a.safe+', '+b.safe+'⟩'};}
  const bank=shelf(leaves);
  const shelves='namespace FourTermInterval.Portable23\n\n'+aux.shelf+
    '\nprivate def verifiedShelf : Shelf := '+bank.tree+'\nprivate theorem shelf_ok : SafeShelf verifiedShelf := '+bank.safe+'\n\n'+
    'def covered (w : Nat) := covers w verifiedShelf\ntheorem continuation_of_covered {w : Nat} (ok : covered w = true) : Continuation w := shelf_sound w verifiedShelf shelf_ok ok\n\n'+
    'theorem even_cap {s : Nat → Bool} (h : Free s 23) : count s 0 23 ≤ 14 := cap29 23 (by decide) s h\n'+
    'theorem odd_cap {s : Nat → Bool} (h : Free s 22) : count s 0 22 ≤ 13 := cap29 22 (by decide) s h\n\nend FourTermInterval.Portable23\n';
  let body='namespace FourTermInterval.PortableLeft\n\n'+logic+aux.packed;
  for(const f of families) {
    const n=(f.p?'odd':'even')+f.k,names=[];
    for(const [i,b] of f.batches.entries()){
      const id=n+'Batch'+String(i).padStart(3,'0');names.push(id);
      body+='\n'+limits+'private def '+id+' : Checked '+f.p+' '+f.target+' :=\n  packet (unpackProfiles '+f.p+' '+b.rows+' '+b.prior+' (Portable23.bitStream "'+b.data+'")) (by decide +kernel)\n';
    }
    body+='\nprivate def '+n+'Packets : List (Checked '+f.p+' '+f.target+') := [\n  '+names.join(', ')+']\n';
    body+=limits+'private theorem '+n+'Complete : validMasks '+(23-f.p)+' '+f.k+' = SparseEnumeration.sparseListed ((collectPackets '+n+'Packets).map Profile.word) := by decide +kernel\n';
  }
  const reflect=orig.slice(orig.indexOf('def backwards (s :'),orig.indexOf('end FourTermInterval')).replace('rw [count_append,last]','rw [Portable23.count_append,last]');
  const geometry=orig.slice(orig.indexOf('namespace FourAP90'),orig.indexOf('end OMA.Erdos142Physical'));
  return header+'\n/-! A 23-point progression-free half of the 90-site interval allows at most 17 points in the other half. The five parity cases replay physical matching witnesses. The continuations use integer combinations of proved shorter interval bounds. -/\n\nnamespace OMA.Erdos142P23\n\n'+
    strip(bound)+'\n'+shelves+'\n'+body+'\n'+aux.finish+'\nnamespace FourTermInterval\n'+reflect+'end FourTermInterval\n\n'+geometry+'end OMA.Erdos142P23\n\n'+aux.registered;
}
