/** Emit documents for the exact original aggregate predicate, with a theorem per catalogue row. */
export function affineModules(verified) {
  const ns='Erdos142Interval90.DenseAffine',modules={},parts=[],groups=[];
  function term(t){
    if(t[0]==='s')return '(.split '+t[1]+' '+term(t[2])+' '+term(t[3])+')';
    return '(.dual '+t[1]+' ['+t[2].map(r=>'⟨'+r.join(',')+'⟩').join(',')+'])';
  }
  let index=0;
  for(let first=0;first<verified.length;first+=12){
    const rows=verified.slice(first,first+12),id=String(index++).padStart(3,'0'),name='DenseAffinePart'+id;
    const words=rows.map(r=>r[0]);
    let lines='import DenseAffine\n\nnamespace '+ns+'\nopen FourTermInterval.AffineCover\nset_option maxRecDepth 131072\nset_option maxHeartbeats 0\n\n';
    let cons='empty';
    for(let i=0;i<rows.length;i++){
      const [word,tree]=rows[i],decl='row'+id+'x'+i;
      lines+='private theorem '+decl+' : Good '+word+' := from_certificate '+term(tree)+' (by decide +kernel)\n\n';
    }
    for(let i=rows.length-1;i>=0;i--)cons='(add row'+id+'x'+i+' '+cons+')';
    lines+='def words'+id+' : List Nat := ['+words.join(', ')+']\n';
    lines+='theorem checked'+id+' : Family words'+id+' := '+cons+'\n#print axioms checked'+id+'\nend '+ns+'\n';
    modules[name]=lines;parts.push(name);groups.push(id);
  }
  let combined='import DenseAffine\n'+parts.map(n=>'import '+n).join('\n')+'\n\nnamespace '+ns+'\nset_option maxRecDepth 131072\n';
  combined+='def words : List Nat := '+groups.map(s=>'words'+s+' ++ ').join('')+'[]\n';
  let proof='empty';for(const s of groups.slice().reverse())proof='(append checked'+s+' '+proof+')';
  combined+='theorem all_checked : Family words := '+proof+'\n';
  combined+='theorem catalogue_opposite {s : Nat → Bool} (free : FourTermInterval.Free s 90)\n'+
    '    (member : FourTermInterval.Extrema.mask s 0 45 ∈ words) (size : FourTermInterval.count s 0 45 = 23) :\n'+
    '    FourTermInterval.count s 45 45 ≤ 17 := opposite (all_checked _ member) free rfl size\n'+
    '#print axioms all_checked\n#print axioms catalogue_opposite\nend '+ns+'\n';
  modules.DenseAffineComplete=combined;
  return {parts,modules};
}
