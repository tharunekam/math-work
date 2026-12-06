'use strict';
const assert=require('node:assert/strict');
let scalar=0,profiles=[];
for(let n0=0;n0<=8;n0++)for(let n1=0;n1<=8;n1++)for(let n2=0;n2<=8;n2++)for(let n3=0;n3<=8;n3++) {
  if(n0+n1+n2+n3!==8||n1+2*n2+3*n3!==6||2*n1+2*n2<12)continue;
  assert.deepEqual([n0,n1,n2,n3],[2,6,0,0]);scalar++;
}
for(let u=0;u<=17;u++)for(let v=0;v<=17;v++)if(2*u+3*v===17)profiles.push([u,v]);
assert.deepEqual(profiles,[[1,5],[4,3],[7,1]]);
const rows=[[1,2],[0,2],[0,1],[2,3],[2,4],[1,3],[1,4],[0,3]];
const adj=rows.map((r,i)=>rows.filter((s,j)=>i!==j&&r.some(x=>s.includes(x))).length);
assert.equal(adj[4],4);
console.log(JSON.stringify({scalar,profiles,adj,status:'passed'}));
