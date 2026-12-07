/** Emit a physical covering tree, its checked subtree lemmas and its final application. */
export function emitCover(data, spec) {
  const {prefix, namespace:ns, baseModule, initialOff:initial, masks:words, conclusion}=spec;
  const seed=BigInt(data.seed),modules={};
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
    batches.push(name);modules[name]='import '+baseModule+'\n'+header+units.slice(i,i+8).join('\n')+end;
  }
  const deps=batches.map(m=>'import '+m).join('\n')+'\n';

  modules[prefix+'Complete']=deps+header+joins.join('\n')+conclusion(root)+end;
  return {batches,units:units.length,joins:joins.length,modules};
}
