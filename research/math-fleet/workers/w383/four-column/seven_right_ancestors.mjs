// Finite temporal columns are 7-bit words, first time in bit zero.
const pattern=[14,3,13,5,12,7,9];
const words=Array.from({length:4},(_,j)=>pattern.reduce((w,x,t)=>w|(((x>>>j)&1)<<t),0));
const entry=words[0]|(words[1]<<7);
function left(s) {
  const b=s&127, c=s>>>7;
  const tb=(b>>>1)|((b&1)<<6);
  return (tb^(b|c))|(b<<7);
}
const chain=[],where=new Map();
let u=entry;
while (!where.has(u)) { where.set(u,chain.length);chain.push(u);u=left(u); }
const preperiod=where.get(u),period=chain.length-preperiod;
let roots=new Set([entry]);const rightDepths=[];
while(roots.size){
  rightDepths.push(roots.size);
  const before=new Set;
  for(let s=0;s<16384;s++) if(roots.has(left(s))) before.add(s);
  roots=before;
}
rightDepths.push(0);
console.log(JSON.stringify({words,entry,preperiod,period,left_chain:chain,
   right_ancestor_counts:rightDepths}));
