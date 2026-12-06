"use strict";

// Check every flat continuation of a fixed output through a later degree.
// At indices coprime to 210 the other eight rows contribute zero to x*C'/C.
function verify(prefix, firstWords, N) {
  const B = firstWords[0].length;
  if (B >= N || prefix.length <= B || prefix[0] !== 1)
    throw Error("invalid input");
  const parity = Array(N+1).fill(0);
  parity[0] = 1;
  for (let k=1; k<=9; k++)
    for (let n=k; n<=N; n++) parity[n] ^= parity[n-k];
  const sites = Array.from({length:N+1}, (_,n) => [2,3,5,7].every(k => n%k));
  const groups = new Map(), suffix = [];
  function drift(a,g,n) {
    let v=0n;
    for (let j=1; j<n; j++) v-=BigInt(a[j])*g[n-j];
    return v;
  }
  function addTarget() {
    const coeff=prefix.concat(suffix), g=[0n], key=[];
    for (let n=1;n<=N;n++) {
      g[n]=BigInt(n*coeff[n])+drift(coeff,g,n);
      if(n>B && sites[n]) key.push(g[n].toString());
    }
    let node=groups;
    for (const value of key) {
      if(!node.has(value)) node.set(value,new Map());
      node=node.get(value);
    }
    node.set("terminal",1+(node.get("terminal")||0));
  }
  let models=0;
  function targets(n){
    if(n===N+1){models++;addTarget();return;}
    for(const v of parity[n]?[1,-1]:[0]){
      suffix.push(v);targets(n+1);suffix.pop();
    }
  }
  targets(prefix.length);
  let visits=0, matches=0, last=B;
  function raw(n,a,g,node) {
    visits++;
    const d=drift(a,g,n);
    for(const sign of [1,-1]){
      const value=d+BigInt(n*sign);
      const next=sites[n]?node.get(value.toString()):node;
      if(!next)continue;
      last=Math.max(n,last);a[n]=sign;g[n]=value;
      if(n===N)matches+=next.get("terminal");
      else raw(n+1,a,g,next);
    }
  }
  for(const word of firstWords) {
    const a=[1,...Array.from(word,ch=>ch==="+"?1:-1)], g=[0n];
    for(let n=1;n<=B;n++)g[n]=BigInt(n*a[n])+drift(a,g,n);
    raw(B+1,a,g,groups);
  }
  return {heldOutput:prefix.length-1,firstWordLength:B,firstWords:firstWords.length,N,models,visits,last,compatiblePairs:matches};
}
module.exports={verify};
