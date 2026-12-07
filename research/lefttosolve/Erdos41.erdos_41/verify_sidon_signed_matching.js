"use strict";
function verify(xs,target) {
  const p=new Set(), rows=[];
  for(let i=0;i<xs.length;i++)for(let j=i;j<xs.length;j++){
    const s=xs[i]+xs[j], key=s.toString();
    if(p.has(key))throw Error("repeated pair sum");
    p.add(key);
    const k=xs.indexOf(s-target);
    if(k!==-1&&k!==i&&k!==j) rows.push([i,j,k]);
  }
  const adj=rows.map((a,i)=>rows.flatMap((b,j)=>i!==j&&a.some(v=>b.includes(v))?[j]:[]));
  const seen=new Set();
  for(let i=0;i<rows.length;i++){
    if(adj[i].length!==2||!adj[adj[i][0]].includes(adj[i][1]))throw Error("not a triangle");
    if(!seen.has(i)){seen.add(i);adj[i].forEach(v=>seen.add(v));}
  }
  return {sites:xs.length,pairSums:p.size,proper:rows.length,triangles:rows.length/3};
}
const first=verify([5n,37n,100n,937n,968n,1095n],1000n);
const tests=[];
for(const k of [1,2,3,4,8,16,32]){
  const C=Array.from({length:3*k},(_,i)=>10n**BigInt(i));
  const T=10n**BigInt(C.length);
  const P=C.map((c,i)=>T+c-C[i%3===2?i-2:i+1]);
  const result=verify([...C,...P],T);
  if(result.proper!==3*k||result.triangles!==k)throw Error("wrong global count");
  tests.push(result);
}
console.log(JSON.stringify({first,tests},null,2));
