"use strict";
function geometry35(rows){const group=new Set([1]);for(const b of [13313n,39937n,10321n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){const m=Number(b%6656n);for(const x of [...group]){let y=x;do{group.add(y);y=y*m%6656}while(y!==x)}}if(group.size!==192)throw Error("group");const discr=new Set(),prod=new Set();const classes=[];for(const row of rows){let ts=[31,223,607];for(const q of row)ts=[...ts.filter(t=>(q+1)%t!==0),q];const sub=[1n];for(const t of ts){if(t%4===3)discr.add(t);else{let len=sub.length;for(let k=0;k<len;k++)sub.push(sub[k]*BigInt(t))}}const good=sub.filter(x=>group.has(Number(x%6656n))).map(String);good.forEach(x=>prod.add(x));classes.push({discriminants:ts.filter(t=>t%4===3),products:good})}return {discriminants:[...discr].sort((a,b)=>a-b),products:[...prod].sort((a,b)=>a.length-b.length||a.localeCompare(b)),classes}}
function manifest35(source,old,before,late,computeNamed36) {
 const baseline=geometry35(old.boundary33);
 if(baseline.discriminants.length!==84||baseline.products.length!==53||!baseline.products.every(x=>before.rootChecks.some(y=>y.tip===x)))throw Error("geometry calibration");
 const {data,rows}=computeNamed36(source,old.poolCertificate),chosen=rows.filter(xs=>xs.length===35);
 const {discriminants,products,classes}=geometry35(chosen),order=(a,b)=>a.length-b.length||a.localeCompare(b);
 const pool=[...new Set([...data.pool.pool,...late.pool].map(String))].sort(order);
 const oldDis=new Set([...before.certificateRows,...late.traceRows].map(x=>Number(x.prime))),oldRoot=new Set([...before.rootChecks,...late.supplementaryRootCases].map(x=>x.tip));
 const newDiscriminants=discriminants.filter(x=>!oldDis.has(x)),newProducts=products.filter(x=>!oldRoot.has(x));
 let rowsWithAllPreviousInputs=0,rowsWithNewDiscriminant=0,rowsWithNewProduct=0;
 const occurrences=new Map();
 for(const x of classes){const a=x.discriminants.some(t=>!oldDis.has(t)),rs=x.products.filter(t=>!oldRoot.has(t));if(!a&&!rs.length)rowsWithAllPreviousInputs++;if(a)rowsWithNewDiscriminant++;if(rs.length)rowsWithNewProduct++;for(const t of rs)occurrences.set(t,(occurrences.get(t)||0)+1)}
 const result={status:"FINITE_GEOMETRY",prior:"0d619504bc151631e11fec0402515534f9ad03de",rowCount:chosen.length,groupOrder:192,discriminants,products,pool,newDiscriminants,newProducts,previouslyCoveredRootProducts:products.length-newProducts.length,previouslyCoveredDiscriminants:discriminants.length-newDiscriminants.length,rowsWithAllPreviousInputs,rowsWithNewDiscriminant,rowsWithNewProduct,newProductOccurrence:Object.fromEntries(occurrences)};
 return result;
}

const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=f=>fs.readFileSync(path.join(__dirname,f),"utf8"),{computeNamed36}=require("./replay-rank-six-named36.cjs");
const replay=manifest35(read("../global/rank-six-singleton-tail.js"),JSON.parse(read("rank-six-34-low.json")),JSON.parse(read("rank-six-33-tip-obstructions.json")),JSON.parse(read("rank-six-late-candidates.json")),computeNamed36);
assert.deepEqual(replay,JSON.parse(read("rank-six-spare35-geometry.json")));
console.log(replay.rowCount,"rows",replay.discriminants.length,"trace inputs",replay.products.length,"exact root products");
