'use strict';
const assert=require('node:assert/strict');
const runs=[];
for(let d=0;d<=39;d++) {
 const possible=[];
 function counts(k,left,degree,sq,profile) {
  if(k===3){if(degree+3*left===d)possible.push({k:[...profile,left],sumSquares:sq+9*left,productSlack:3120-120*d+d*d-sq-9*left});return;}
  for(let n=0;n<=left;n++)counts(k+1,left-n,degree+k*n,sq+k*k*n,[...profile,n]);
 }
 counts(0,13,0,0,[]);
 for(const row of possible)assert.ok(row.sumSquares*13>=d*d);
 if(d>=36)assert.ok(possible.every(r=>r.productSlack<0));
 if(d>=35)runs.push({degree:d,profiles:possible});
}
assert.equal(29*29<845,true);
assert.equal(30*30>=845,true);
console.log(JSON.stringify(runs,null,2));
