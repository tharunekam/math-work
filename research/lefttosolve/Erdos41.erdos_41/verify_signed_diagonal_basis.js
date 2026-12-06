"use strict";

function ensure(a,e) { if (!a) throw Error(e); }
function run(code) {
  const A=[0n], type=new Map([[0n,true]]);
  const bound=12, window=[];
  for (let i=1;i<=bound;i++) window.push(BigInt(i),-BigInt(i));
  const desired=x => x===0n || ((Number((x<0n?-x:x)%5n)+code+(x<0n?1:0))%4<2);
  const abs=x=>x<0n?-x:x;
  let tickets=0, stages=0;
  for (const y of window) {
    if (type.has(y)) continue;
    const p=128n*(A[A.length-1]+BigInt(bound)+1n), n=A.length;
    const next=desired(y)?[p,2n*p-y]:[p,16n*p,17n*p-y];
    stages++;
    for (const x of next) {
      ensure(x>A[A.length-1]&&!type.has(x),"new vertex was previously represented");
      type.set(x,true); A.push(x);
    }
    for (let i=0;i<A.length;i++) for (let j=i;j<A.length;j++) for(let k=0;k<A.length;k++) {
      if (i===k||j===k||Math.max(i,j,k)<n) continue;
      const x=A[i]+A[j]-A[k];
      ensure(!type.has(x),"proper signed collision");
      ensure(abs(x)*2n>=p||(x===y&&(i===j)===desired(y)),"incidental low signed value");
      type.set(x,i===j);tickets++;
    }
  }
  for(const y of window) ensure(type.get(y)===desired(y),"prescribed type failed");
  const sums=new Set();
  for(let i=0;i<A.length;i++) for(let j=0;j<=i;j++) for(let k=0;k<=j;k++) {
    const s=A[i]+A[j]+A[k];ensure(!sums.has(s),"B3 collision");sums.add(s);
  }
  const holes=Array.from(type.values()).filter(v=>!v).length;
  ensure(holes===A.length*(A.length-1)*(A.length-2)/2,"wrong exact offdiagonal count");
  return {stages,vertices:A.length,tickets,triples:sums.size,holes};
}
const totals={rows:0,stages:0,vertices:0,tickets:0,triples:0,holes:0};
for(let i=0;i<4;i++) {const row=run(i);totals.rows++;for(const k of Object.keys(row))totals[k]+=row[k];}
console.log(JSON.stringify(totals));
