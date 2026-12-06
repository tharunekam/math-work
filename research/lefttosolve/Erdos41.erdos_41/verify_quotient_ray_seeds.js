"use strict";

function ensure(ok,why) { if (!ok) throw Error(why); }
function marks(n) {
  const list=[0],taken=new Set();
  for (let i=1;i<n;i++) {
    let y=list[i-1]+1;
    while (list.some(x=>taken.has(y-x))) y++;
    for (const x of list) taken.add(y-x);
    list.push(y);
  }
  return list.map(t=>128*t);
}
function audit(A,b) {
  A.sort((x,y)=>x<y?-1:x>y?1:0);
  const G=new Set(),S=new Set();
  for (let i=0;i<A.length;i++) for (let j=0;j<=i;j++) {
    if (i!==j) {
      const d=A[i]-A[j]; ensure(d>0n&&!G.has(d),"repeated difference"); G.add(d);
    }
    for (let k=0;k<=j;k++) {
      const v=A[i]+A[j]+A[k]; ensure(!S.has(v),"equal triple sum"); S.add(v);
    }
  }
  let defect=0;
  for (const g of G) if (g%b===0n&&!G.has(g/b)) defect++;
  return [S.size,G.size,defect];
}
let rows=0,triples=0,gaps=0,losses=0;
for (const radix of [3,4,5,8]) for (let r=1;r<=4;r++) for (const depth of [3,5]) {
  const b=BigInt(radix), raw=marks(7*r), sites=[], pop=Array(radix).fill(0);
  for (let j=0;j<r;j++) {
    const part=raw.slice(7*j,7*j+7),s=1+j%(radix-1);
    let x=BigInt(s)*part.reduce((n,p)=>n+b**BigInt(p-part[0]),0n);
    pop[s]++;
    for (let k=0;k<depth;k++,x*=b) sites.push(x);
  }
  const [t,d,e]=audit(sites,b);
  ensure(e<=pop.reduce((n,x)=>n+x*(x-1)/2,0),"seed defect exceeded");
  rows++;triples+=t;gaps+=d;losses+=e;
}
for (const b of [3n,4n,5n]) for (let word=0;word<128;word++) {
  const A=[0n,1n];let last=1n;
  for (let k=0;k<7;k++) { last=last*b+1n+BigInt((word>>k)&1); A.push(last); }
  const [t,d,e]=audit(A,b);ensure(e===0,"missing quotient on prefix path");
  rows++;triples+=t;gaps+=d;losses+=e;
}
console.log(JSON.stringify({rows,triples,gaps,losses}));
