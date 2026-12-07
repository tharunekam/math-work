"use strict";
const rows = [1n,100n,101n], columns = [1n,10n,11n];
function signedPair(labels, omitted) {
  const remaining=labels.filter(x=>x!==omitted);
  for (const a of [remaining[0],-remaining[0]])
    for(const b of [remaining[1],-remaining[1]])
      if(a+b===omitted) return [a,b];
  throw Error("normalization failed");
}
const certs=[];
for (const r of rows) for (const c of columns) {
  const [s1,s2]=signedPair(rows,r), [t1,t2]=signedPair(columns,c);
  const sites=[0n,-s1*t1,-s2*t2,s1*t2,s2*t1].sort((a,b)=>Number(a-b));
  const row=sites.map(x=>x-sites[0]+1n);
  const sums=new Set();
  for(let i=0;i<row.length;++i)for(let j=0;j<=i;++j)for(let k=0;k<=j;++k)
    sums.add(row[i]+row[j]+row[k]);
  if(sums.size!==35) throw Error("B3 failed");
  const gaps=new Set();
  for(let i=0;i<row.length;++i)for(let j=0;j<i;++j)gaps.add(row[i]-row[j]);
  for(const a of rows)for(const b of columns)
    if(gaps.has(a*b) === (a===r&&b===c))throw Error("incorrect nine-gap hole");
  certs.push({missing:Number(r*c), row:row.map(Number)});
}
console.log(JSON.stringify(certs));
