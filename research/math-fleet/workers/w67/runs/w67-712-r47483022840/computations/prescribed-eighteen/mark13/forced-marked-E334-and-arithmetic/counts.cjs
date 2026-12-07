'use strict';const assert=require('node:assert/strict');const C=(n,k)=>k===2?n*(n-1)/2:0;
const early=Array.from({length:4},(_,s)=>1133-13*s-(78*9+39*10+3*9));
assert.deepEqual(early,[14,1,-12,-25]);assert.equal(C(15,2)-C(11,2),50);assert.equal(333-275,58);
const cases=new Set();for(let r=10;r<=13;r++)for(let e0=0;e0<=3;e0++)for(let e1=0;e1<=3;e1++)for(let e2=0;e2<=3;e2++){const E=[e0,e1,e2];if(13-r+e0+e1+e2>3)continue;
for(let n0=0;n0<=r;n0++)for(let n1=n0;n1<=r;n1++)for(let n2=n1;n2<=r;n2++){const N=[n0,n1,n2];if(n0+n1+n2>r)continue;
if(N.some((v,i)=>r-v>8-E[i]))continue;
if(N.some((v,i)=>N.some((u,j)=>u>0&&j!==i)&&r-v>7-E[i]))continue;
cases.add([r,...E,...N].join(','));}}
assert.deepEqual([...cases].sort(),['10,0,0,0,3,3,3','10,0,0,0,3,3,4']);assert.ok(10>9);assert.ok(6<7&&7<8);
console.log(JSON.stringify({earlyBounds:early,s3profiles:[...cases].sort(),requiredDeletion:{order:16,edges:334,pairCodegree:11}}));