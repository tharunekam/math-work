"use strict";
// Run using node check_finite_center_folding.js. All integers in this file are exact JS safe integers.
function sumCount(a) {
  const seen = new Set();
  let triples = 0;
  for (let i=0; i<a.length; i++) for (let j=i; j<a.length; j++)
    for (let k=j; k<a.length; k++) {
      const s=a[i]+a[j]+a[k];
      if (!Number.isSafeInteger(s)) throw new Error('unsafe arithmetic');
      seen.add(s); triples++;
    }
  return [seen.size,triples];
}
function isB3(a) { const [d,n]=sumCount(a); return d===n; }
function tags(k) {
  if (k===1) return [0,1];
  let p=2*k;
  function prime(p) {
    for (let i=2; i*i<=p; i++) if (p%i===0) return false;
    return p>=5;
  }
  while(!prime(p)) p++;
  const r=3*p;
  return Array.from({length:2*k},(_,j)=>j+r*(j*j%p)+r*r*(j*j*j%p));
}
function fold(a,cs) {
  const t=tags(cs.length), m=3*Math.max(...t)+1;
  if (!isB3(t)) throw new Error('tag collision');
  const ds=[], b=a.map(x=>{
    let i=0;
    for (let j=1; j<cs.length; j++) if (Math.abs(x-cs[j])<Math.abs(x-cs[i])) i=j;
    const d=Math.abs(x-cs[i]);
    ds.push(d);
    return m*d+t[2*i+Number(x<cs[i])];
  });
  const [distinct,triples]=sumCount(b);
  if (distinct!==triples) throw new Error('fold collision');
  for (const h of ds)
    if (b.filter(x=>x<=m*h+Math.max(...t)).length < ds.filter(d=>d<=h).length)
      throw new Error('window count lost');
  return triples;
}
function run() {
  let one=0,multi=0,triples=0;
  for(let a=0;a<=11;a++)for(let b=a+1;b<=12;b++)for(let c=b+1;c<=13;c++){
    const row=[a,b,c]; if(!isB3(row))continue;
    for(let x=-1;x<=14;x++){triples+=fold(row,[x]);one++;}
    for(let x=0;x<=12;x+=3)for(let y=x+1;y<=14;y+=3){
      triples+=fold(row,[x,y]);multi++;
    }
  }
  const cases=[];
  for (const p of [13,23,31]) {
    const r=3*p, row=Array.from({length:p},(_,i)=>i+r*(i*i%p)+r*r*(i*i*i%p));
    if(!isB3(row)) throw new Error('bad parent');
    const centers=[0,Math.floor(Math.max(...row)/5),Math.floor(3*Math.max(...row)/4)];
    cases.push({sites:p,centers:centers.length,triples:fold(row,centers)});
  }
  const failure=[];
  for(let m=1;m<=3;m++){
    const b=7, k=Math.max(2,m), row=[0,b,(k+1)*b+k/m], coded=row.map(x=>m*Math.abs(x-b)+Number(x<b));
    if(!isB3(row)||new Set(coded).size!==3||isB3(coded))throw new Error('sharpness example');
    failure.push({radix:m,input:row,output:coded});
  }
  return {oneCenterChecks:one,twoCenterChecks:multi,sortedTriplesInSmallChecks:triples,largerCases:cases,smallerRadixFailures:failure};
}
console.log(JSON.stringify(run(),null,2));
