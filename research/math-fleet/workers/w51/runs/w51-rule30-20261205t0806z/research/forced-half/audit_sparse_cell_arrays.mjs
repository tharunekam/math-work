import assert from 'node:assert/strict';

function physical(p,z,positions,last) {
  let row=Array.from({length:last+1},(_,j)=>positions.includes(j));
  for(let t=0;t<=last;t++){
    const on=Boolean((z>>>(t%p))&1), next=Boolean((z>>>((t+1)%p))&1);
    if(on&&row[0]===next)return t;
    const newRow=[];
    for(let j=0;j+1<row.length;j++)newRow.push(row[j+1] !== (row[j] || (j===0?on:row[j-1])));
    row=newRow;
  }
  return undefined;
}
let checked=0,maxAge=0;
for(let p=1;p<=6;p++)for(let z=1;z<2**p;z++){
  const visit=(positions,lo,left)=>{
    const t=physical(p,z,positions,187);
    assert(t!==undefined);maxAge=Math.max(maxAge,t);checked++;
    if(left>0)for(let j=lo;j<=12;j++)visit([...positions,j],j+1,left-1);
  };
  visit([],0,3);
}
let distant=0;
for(let p=1;p<=9;p++)for(let z=1;z<2**p;z++)for(const positions of [
  [2,67,128],[2,74,114],[3,1024,1000000000],[0,7,1000000000],[121,199,1000000000]]){
  assert(physical(p,z,positions,187)!==undefined);distant++;
}
assert.equal(physical(9,128,[2,67,128],187),187);
assert.equal(physical(9,128,[2,74,114],187),187);
console.log(JSON.stringify({checked,maxAge,distant,sharpAge:187},null,2));
