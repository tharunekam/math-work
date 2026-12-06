/** Enumerate one physical decomposition tree for each distinct realizable
 * raw leaf inventory. If a label is already available it may also be expanded.
 * A candidate is retained only when its subtrees have disjoint raw leaves.
 * The explicit bound applies per parent and is reported whenever reached. */
export function substitutionSupports(word, possible, rules, limit=96) {
  const raw=BigInt('0x'+word),allowed=BigInt('0x'+possible),tables=new Map,capped=new Set;
  let combinations=0;
  const map=k=>{if(!tables.has(k))tables.set(k,new Map);return tables.get(k);};
  for(let m=raw;m;m&=m-1n){const bit=m&-m;map(bit.toString(2).length).set(bit,null);}
  for(const r of rules){
    if((r.children&allowed)!==r.children||!(r.bit&allowed))continue;
    const table=map(r.parent);
    if(table.size>=limit){capped.add(r.parent);continue;}
    const choices=r.labels.map(k=>[k,tables.get(k)]);
    if(choices.some(q=>!q[1]?.size))continue;
    choices.sort((a,b)=>a[1].size-b[1].size||a[0]-b[0]);
    const chosen=[];
    function join(i,used){
      if(table.size>=limit){capped.add(r.parent);return;}
      if(i===choices.length){
        combinations++;
        if(!table.has(used))table.set(used,{rule:r.id,leaves:chosen.slice()});
        return;
      }
      const [child,words]=choices[i];
      for(const mask of words.keys())if(!(used&mask)){
        chosen.push([child,mask.toString(16)]);join(i+1,used|mask);chosen.pop();
        if(table.size>=limit){capped.add(r.parent);return;}
      }
    }
    join(0,0n);
  }
  return {tables,capped:[...capped],combinations};
}

export function prepareRules(raw) {
  return raw.map(([parent,s,...id])=>{
    const children=BigInt('0x'+s),labels=[];
    for(let m=children;m;m&=m-1n)labels.push((m&-m).toString(2).length);
    if(!labels.length || labels.at(-1)>=parent)throw Error('improper rule');
    return {parent,bit:1n<<BigInt(parent-1),children,labels,id};
  }).sort((a,b)=>a.parent-b.parent);
}
