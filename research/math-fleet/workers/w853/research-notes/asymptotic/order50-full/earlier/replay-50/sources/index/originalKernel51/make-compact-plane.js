"use strict";
const assert=require('node:assert/strict'),{runtime}=require('./cell-runtime');
function generate(key){
 const data=require('./prefix-inputs.json'),centers=require('./reference-centers.json');
 const sources={...data.sources};const before='return {lower,scale:U*U};';assert.equal(sources['tangent.js'].split(before).length,2);
 sources['tangent.js']=sources['tangent.js'].replace(before,'return {lower,scale:U*U,slopes,logs};');
 const R=runtime({sources,data:{}}),G=R.get('transposition-panels').groups(51),Q=R.get('tangent'),F=R.get('four-block-certificate');
 const input=key<95?centers.initial[key-1]:centers.trained[key-95],unit=key<95?1:1000;
 const t=Q.makeTangent(input,G,BigInt(data.natural.naturalPermanent),F.columnWeights(input.map(v=>v/unit)));
 const floor=(x,y)=>x<0n?-((-x+y-1n)/y):x/y,id=Array.from({length:51},(_,d)=>d);
 return {key,base:Number(floor(1000000000n*t.lower(id),t.scale)),sl:t.slopes.map(String),lg:t.logs.map(String)};
}
module.exports={generate};
if(require.main===module){
 const k=Number(process.argv[2]),prior=require('./compact-planes.json');assert(Number.isInteger(k)&&k>=1&&k<=192);
 const p=generate(k);assert.deepEqual(p,{...prior.rows[k-1],lg:prior.logs});console.log('verified reference',k);
}
