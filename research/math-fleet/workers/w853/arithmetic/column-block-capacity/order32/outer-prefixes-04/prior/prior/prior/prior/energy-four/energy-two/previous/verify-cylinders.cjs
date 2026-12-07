"use strict";
const assert=require("node:assert/strict"),spec=require("./manifest.json"),api=require("./core/loader")(require("./core/stock-inputs.json"));
const {pairBound}=require("./endpoints37/pair-price"),refs={natural:require("./endpoints37/bank-natural.json"),swap12:require("./endpoints37/bank-swap12.json")},lg=api.get("./tangent").logBounds,minor=api.get("./sparse-inner-minors").minorWithOmissions,got=[];
for(let k=0;k<spec.cylinderFiles.length;k++){const r=require("./"+spec.cylinderFiles[k]),p=r.prefix,ref=refs[r.basis],f=Array(32).fill(0),known=new Set(p);assert.deepEqual(p,spec.cylinders[k]);assert.equal(known.size,p.length);
 p.forEach((d,i)=>{assert(Number.isInteger(d)&&d>0&&d<32);f[d]=i+1;});const a=[];for(let d=1;d<32;d++)if(!f[d])a.push(d);
 a.sort((x,y)=>BigInt(ref.weights[x])>BigInt(ref.weights[y])?-1:BigInt(ref.weights[x])<BigInt(ref.weights[y])?1:x-y);a.forEach((d,i)=>f[d]=p.length+i+1);
 assert.deepEqual(f,r.profile);for(const [i,j,a,b] of r.boxes)for(const d of [Math.abs(i-a),Math.abs(j-b),Math.abs(i-b),Math.abs(j-a)])assert(known.has(d));
 const q=pairBound({reference:ref,profile:f,natural:refs.natural.permanent,boxes:r.boxes,logBounds:lg,minor,rationalOnly:true});assert.equal(q.initial,r.initial);assert.equal(q.score,r.pinskerScore);assert(q.strict);
 let fact=1n;for(let j=2;j<=31-p.length;j++)fact*=BigInt(j);got.push({prefix:p,boxes:r.boxes.length,strict:String(fact)});}
console.log(JSON.stringify(got));