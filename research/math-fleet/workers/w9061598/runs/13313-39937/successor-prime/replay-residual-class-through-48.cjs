"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function scanResidualPrimeClass(low, high, smallLimit=50000) {
  const m=39936,c=13313;
  const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
  const first=Math.ceil((low-c)/m),last=Math.floor((high-c)/m);
  const composite=new Uint8Array(smallLimit+1),classes=[];
  for (let p=2;p<=smallLimit;p++) {
    if (composite[p]) continue;
    for(let n=p*p;n<=smallLimit;n+=p) composite[n]=1;
    if (m%p===0) {if (c%p===0) throw Error("nonunit constant");continue}
    let power=p-2,b=m%p,inv=1;
    while(power>0){if(power%2)inv=inv*b%p;b=b*b%p;power=Math.floor(power/2)}
    if ((m%p)*inv%p!==1) throw Error("inverse error");
    classes.push([p,(p-((c%p)*inv)%p)%p]);
  }
  let survivors=0,divisors=[];
  for (let right=last;right>=first;right-=1048576) {
    const left=Math.max(first,right-1048575),length=right-left+1;
    const excluded=new Uint8Array(length);
    for(const [p,residue] of classes) {
      for(let k=(right%p-residue+p)%p;k<length;k+=p)excluded[k]=1;
    }
    for(let j=0;j<length;j++) {
      if(excluded[j])continue;
      const r=m*(right-j)+c;
      if(!Number.isSafeInteger(r))throw Error("range");
      survivors++;
      if(C%BigInt(r)===0n)divisors.push(r);
    }
  }
  return {low,high,firstK:first,lastK:last,indices:last-first+1,survivors,divisors,smallPrimeLimit:smallLimit}
}
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"residual-class-through-48.json"),"utf8"));
let last=2**43,count=0,survivors=0;
for (const row of expected.blocks) {
  assert.equal(row.low,last+1);
  const actual=scanResidualPrimeClass(row.low,row.high,row.smallPrimeLimit);
  assert.deepEqual(actual,row);
  count+=row.indices;survivors+=row.survivors;last=row.high;
}
assert.equal(last,2**48);assert.equal(count,expected.indices);assert.equal(survivors,expected.survivors);
console.log({last,count,survivors});
