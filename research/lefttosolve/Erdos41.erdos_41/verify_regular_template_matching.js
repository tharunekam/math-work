// Node 18+. Maximum cardinality matching under absolute position tolerance.
// Cross-check the one-dimensional greedy algorithm used to measure template capture.
"use strict";
function greedy(a,b,t){
  a=[...a].sort((x,y)=>x-y);b=[...b].sort((x,y)=>x-y);
  let i=0,j=0,n=0;
  while(i<a.length&&j<b.length){if(a[i]<b[j]-t)++i;else if(b[j]<a[i]-t)++j;else{++i;++j;++n;}}
  return n;
}
function brute(a,b,t,i=0,mask=0){
  if(i===a.length)return 0;
  let best=brute(a,b,t,i+1,mask);
  for(let j=0;j<b.length;++j)if(!(mask&(1<<j))&&Math.abs(a[i]-b[j])<=t)
    best=Math.max(best,1+brute(a,b,t,i+1,mask|(1<<j)));
  return best;
}
function run(){
  let checks=0,withDuplicates=0;
  for(let a=0;a<64;++a)for(let b=0;b<64;++b)for(let t=0;t<3;++t){
    const A=Array.from({length:6},(_,i)=>i).filter(i=>a&(1<<i));
    const B=Array.from({length:6},(_,i)=>[0,1,1,3,4,6][i]).filter((x,i)=>b&(1<<i));
    if(greedy(A,B,t)!==brute(A,B,t))throw Error("matching");
    if(B.length!==new Set(B).size)++withDuplicates;++checks;
  }return {exactMatchingTests:checks,templatesWithRepeatedCoordinates:withDuplicates};
}
console.log(JSON.stringify(run(),null,2));