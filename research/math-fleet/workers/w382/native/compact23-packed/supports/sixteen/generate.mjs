/** Translate physical split coverage into separately replayed ordinary Lean declarations. */
export function generateCoverModules(data) {
  const seed=BigInt(data.seed),words=data.words.map(w=>String(seed|(BigInt(w)<<45n)));
  const initial=Array.from({length:45},(_,i)=>i).filter(i=>!(seed>>BigInt(i)&1n));
  const ns='Erdos142Interval90.SixteenFibre',modules={},prefix='SixteenCover';
  function size(t){return t.site===undefined?1:1+size(t.no)+size(t.yes);}
  function term(t){
    if(t.hit!==undefined)return '(.hit '+words[t.hit]+')';
    if(t.pool!==undefined)return '(.cap '+t.pool+' '+JSON.stringify(t.groups)+')';
    return '(.fork '+t.site+' '+term(t.no)+' '+term(t.yes)+')';
  }
  const units=[],joins=[];
  function create(t,on,off){
    const goal='Covers '+on+' '+JSON.stringify(off);
    if(size(t)<=9){
      const id=units.length,name='coverPiece'+id;
      units.push('theorem '+name+' : '+goal+' :=\n  leaf '+term(t)+' (by decide +kernel)\n');
      return name;
    }
    const n=create(t.no,on,[t.site,...off]),y=create(t.yes,on|(1n<<BigInt(t.site)),off);
    const name='coverJoin'+joins.length;
    joins.push('theorem '+name+' : '+goal+' :=\n  fork (j := '+t.site+') (by decide) '+n+' '+y+'\n');
    return name;
  }
  const root=create(data.tree,seed,initial);
  const header='\nnamespace '+ns+'\nopen Erdos142Interval90.SparseMidpoint\nset_option maxRecDepth 131072\nset_option maxHeartbeats 0\n\n';
  const end='\nend '+ns+'\n';
  const batches=[];
  for(let i=0;i<units.length;i+=8){
    const name=prefix+'Part'+String(i/8).padStart(3,'0');
    batches.push(name);modules[name]='import SixteenFibre\n'+header+units.slice(i,i+8).join('\n')+end;
  }
  const deps=batches.map(m=>'import '+m).join('\n')+'\n';
  modules[prefix+'Complete']=deps+header+joins.join('\n')+'\ntheorem covered : Covers seed initialOff := '+root+'\n'+
    '\ntheorem sharp_right_bound {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) : rightCount s ≤ 15 := upper covered free known\n'+
    '\ntheorem all_right_maximizers {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) :\n    rightCount s = 15 ↔ ∃ w ∈ words, sameRight s w := equality_iff covered free known\n'+
    '\n#print axioms covered\n#print axioms sharp_right_bound\n#print axioms all_right_maximizers\n#print axioms realizes\n#print axioms different_right_masks\n'+end;
  return {batches,units:units.length,joins:joins.length,modules};
}
