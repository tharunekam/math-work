"use strict";
const assert=require("node:assert/strict");
const choose3=n=>n*(n-1n)*(n-2n)/6n;
let value=160n,oldChoose=choose3(13n);
const milestones={13:"160"};
for(let n=14n;n<=4096n;n++){
 const count=choose3(n);
 const average=(n*value)/(n-3n);
 const byTriples=(value*count)/oldChoose;
 const byIncrease=value+3n*value/(n-3n);
 assert.equal(average,byTriples);assert.equal(average,byIncrease);
 assert((n-3n)*average<=n*value);assert(n*value<(n-3n)*(average+1n));
 value=average;oldChoose=count;
 if(n<=24n||[32n,64n,128n,256n,512n,1024n,2048n,4096n].includes(n))milestones[n]=String(value);
}
const p=785779807n,q=1430607360n;
assert.equal(value,6286238456n);assert.equal(choose3(4096n),11444858880n);
assert.equal(q*value,p*choose3(4096n));
assert.equal(5n*q-9n*p,81018537n);assert.equal(3n*(2n*p-q),422856762n);
assert.equal(5n*q-4n*p,4009917572n);
console.log(JSON.stringify({origin:13,endpoint:4096,milestones,choose4096:String(choose3(4096n)),signedDensity:[String(p),String(q)],gapBelowFiveNinths:["27006179","4291822080"],weightedCubic:["2216387167","4291822080"]},null,2));
