/** Assemble the branch theorem against the physical roster and replay every filtered row weight. */
export function emitIntegral(raw, proof) {
  const rows=raw.trim().split(/\r?\n/).map(l=>l.trim().split(/\s+/).slice(0,2).map(Number));
  const cols=[];
  for(let d=1;3*d<90;d++)for(let a=Math.max(0,45-2*d);a<45-d&&a+3*d<90;a++) cols.push(32*a+d);
  function falls(row,c) {
    const a=Math.floor(c/32),d=c%32;
    return [a,a+d,89-a-2*d,89-a-3*d].every((p,i)=>Math.floor(row[i<2?0:1]/2**p)%2===1);
  }
  const list=xs=>'['+xs.join(', ')+']';
  const lines=['import IntegralCover','', 'namespace Erdos142Interval90.IntegralCover',
    'open Erdos142Interval90.ResidualSteps','set_option maxHeartbeats 0','set_option maxRecDepth 131072',''];
  const checked=[], seen=new Set();
  function visit(history,chosen,absent) {
    const path=history.map(([i,v])=>i+':'+v).join(','),node=proof.tree[path];
    if(!node||seen.has(path))throw Error('invalid branch '+path);
    const label='node'+seen.size;seen.add(path);
    const width=proof.target-chosen.length, prop='Bound '+list(chosen)+' '+list(absent)+' '+width;
    if('split' in node) {
      const idx=node.split,c=cols[idx];
      if(c===undefined||chosen.includes(c)||absent.includes(c))throw Error('invalid split');
      const left=visit([...history,[idx,0]],chosen,[c,...absent]);
      const right=visit([...history,[idx,1]],[c,...chosen],absent);
      lines.push('private theorem '+label+' : '+prop+' := branch '+c+' '+left+' '+right,'');
      return label;
    }
    const sparse=node.weight.filter(([i])=>!chosen.some(c=>falls(rows[i],c)));
    const mass=sparse.reduce((n,[,w])=>n+w,0);
    const cap=Math.max(...cols.filter(c=>!absent.includes(c)).map(c=>
      sparse.reduce((n,[i,w])=>n+(falls(rows[i],c)?w:0),0)));
    const excess=mass-(width-1)*cap;
    if(!Number.isSafeInteger(mass)||excess<=0||Number(node.reward)>mass||cap>Number(node.capacity))
      throw Error('unfunded leaf '+path);
    const weight='weights'+label.slice(4);
    lines.push('private def '+weight+' : List (Board × Nat) := [',
      sparse.map(([i,w])=>'  (⟨'+rows[i][0]+', '+rows[i][1]+'⟩, '+w+')').join(',\n')+']','',
      'private theorem '+label+' : '+prop+' := by',
      '  apply weighted_leaf (cap := '+cap+') (rows := '+weight+')',
      '  decide +kernel','');
    checked.push({path,chosen,absent,rows:sparse.length,mass,cap,excess});
    return label;
  }
  const top=visit([],[],[]);
  if(seen.size!==Object.keys(proof.tree).length)throw Error('unreachable node');
  const theorem='cover_at_least_'+proof.target;
  lines.push('theorem '+theorem+' (D : List Nat)',
    '    (cover : ∀ b ∈ roster, ∃ c ∈ D, physical b c = true) : '+proof.target+' ≤ D.length :=',
    '  unrestricted '+top+' D cover','','#print axioms '+theorem,'',
    'end Erdos142Interval90.IntegralCover','');
  return {lean:lines.join('\n'),checked};
}
