'use strict';
// node signed_anchor_minimizers.js TARGET NUMERATOR DENOMINATOR PREFIX_CSV
function anchoredMinimizers(target,p,q,seed) {
  const tight=[];
  for(let r=1;r<=target;r++) if(p*r**3%q===0)tight.push(r);
  if(tight.length!==1 || tight[0]<=seed.length) throw Error('need a unique later integral anchor');
  const rank=tight[0], anchor=p*rank**3/q, M=Math.floor(p*target**3/q);
  if(!Number.isSafeInteger(M)||M<anchor)throw Error('unsafe endpoint');
  let nodes=0,oneAllowed=0;const answers=[],initial=[...seed,anchor];
  const tripleSet=new Set();
  for(let i=0;i<initial.length;i++) for(let j=i;j<initial.length;j++) for(let k=j;k<initial.length;k++) {
    const z=initial[i]+initial[j]+initial[k];
    if(tripleSet.has(z))return {seed,tight,anchor,nodes,oneAllowed,answers};
    tripleSet.add(z);
  }
  function add(m,x) {
    const next=Array(12),left=BigInt(x),right=BigInt(M-x);
    for(let i=0;i<12;i++) {
      let v=m[i];
      if(i>=3)v|=next[i-3]<<left;
      if(i%3)v|=next[i-1]<<right;
      next[i]=v;
    }
    return next;
  }
  let masks=Array(12).fill(0n);masks[0]=1n;
  for(const x of initial)masks=add(masks,x);
  const row=seed.slice();
  function descend(m) {
    nodes++;
    const k=row.length+1;
    if(k===rank) {row.push(anchor);descend(m);row.pop();return;}
    if(k===target+1){answers.push(row.slice());return;}
    const lo=row.at(-1)+1,hi=Math.floor(p*k**3/q);
    if(lo>hi)return;
    let avail=(~(m[11]>>BigInt(2*M+lo)))&((1n<<BigInt(hi-lo+1))-1n),offset=lo;
    while(avail!==0n){
      let word=Number(avail&0xffffffffn)>>>0;
      while(word!==0){
        const b=(word & -word)>>>0,x=offset+31-Math.clz32(b);
        word=(word&(word-1))>>>0;oneAllowed++;
        if(((m[10]>>BigInt(M+2*x))&1n)||((m[9]>>BigInt(3*x))&1n))continue;
        row.push(x);descend(add(m,x));row.pop();
      }
      offset+=32;avail>>=32n;
    }
  }
  if(!seed.some((a,i)=>a*q>p*(i+1)**3))descend(masks);
  return {seed,tight,anchor,nodes,oneAllowed,answers};
}
if(typeof require!=='undefined'&&require.main===module) {
  const [target,p,q,seed]=process.argv.slice(2);
  console.log(JSON.stringify(anchoredMinimizers(+target,+p,+q,seed.split(',').map(Number))));
}
