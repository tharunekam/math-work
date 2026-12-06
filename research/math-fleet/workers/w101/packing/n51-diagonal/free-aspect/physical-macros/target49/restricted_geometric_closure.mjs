// Keep exactly those intermediate inventories that can still discard every
// forbidden label by valid geometric substitutions. The optimistic single-label
// feasibility test only removes provably dead roots. Transitions retain the
// original disjointness condition, including on intermediate inventories.
export function restrictedGeometricClosure(hist, others, rules,allowed) {
 const shifts=Array.from({length:321},(_,i)=>1n<<BigInt(i)),can=Array(321).fill(false),by=Array.from({length:321},()=>[]);
 for(const [k,h]of rules){if(k>320)throw Error('Unsupported parent');const m=BigInt('0x'+h);if(!m||(m>>(BigInt(k)-1n)))throw Error('Substitution must decrease every label');by[k].push(m);}
 let eligible=0n;
 for(let k=1;k<by.length;k++){const viable=by[k].filter(m=>!(m&~eligible));by[k]=viable;
  if((allowed&shifts[k-1])||viable.length){can[k]=true;eligible|=shifts[k-1];}}
 const required=new Set([...others].map(h=>BigInt('0x'+h))),roots=new Set(),positive=new Set(),seen=new Set(),queue=[],ancestry=[];
 let allRoots=0,fromHist=0;
 function start(m){if(!m)throw Error('Invalid root inventory');allRoots++;
  if(m&~eligible||roots.has(m))return;roots.add(m);queue.push(m);seen.add(m);ancestry.push(null);}
 for(const m of hist){fromHist++;required.delete(m);start(m);}
 for(const m of required)start(m);
 let attempted=0,compatible=0;for(let pos=0;pos<queue.length;pos++){
  const m=queue[pos];if(!(m&~allowed))positive.add(m);
  for(let t=m,k=1;t;t>>=1n,k++)if(t&1n){if(k>=by.length)throw Error('Unknown parent');const rest=m^shifts[k-1];
   for(const child of by[k]){attempted++;if(rest&child)continue;compatible++;const next=rest|child;
    if(!seen.has(next)){seen.add(next);queue.push(next);ancestry.push([pos,k,child.toString(16)]);}}}
 }
 const row=new Map(queue.map((v,i)=>[v,i]));return {fromHist,allRoots,survivingRoots:roots.size,visited:seen.size,attempted,compatible,
  positive:[...positive].map(m=>{let i=row.get(m),steps=[];while(ancestry[i]){const [par,k,h]=ancestry[i];steps.push([k,h]);i=par;}
   return {mask:m.toString(16),root:queue[i].toString(16),replacements:steps.reverse()};})};
}
