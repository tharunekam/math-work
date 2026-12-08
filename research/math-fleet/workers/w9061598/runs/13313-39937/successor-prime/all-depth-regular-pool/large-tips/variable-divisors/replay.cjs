"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function cofactorHits(base,labels,end){
 const b=BigInt(base),rows=[];
 for(const item of labels){const q=BigInt(item);if(q<5n||!(q&1n))throw Error('odd modulus');const target=q-3n;let x=b%q;const indices=[];
   for(let v=0;v<end;v++){if(x===target)indices.push(v);x=x*x%q}
   if(indices.length)rows.push({q:String(q),indices});
 }
 return rows;
}
function secondaryBound(base,allRows,width=4096){
 const b=BigInt(base),modulus=1n<<BigInt(width),mask=modulus-1n,by=Array.from({length:width+16},()=>[]);for(const row of allRows)for(const v of row.indices)by[v].push(BigInt(row.q));
 let k=((b+3n)/4n)&mask,best=-Infinity,maxFactors=0,selections=0,equality=[],maxVal=0,stop=-1;
 function valuation2(t){if(!t)throw Error('exact-word width was reached');let n=0;while(!(t&1n)){n++;t>>=1n}return n}
 for(let v=0;v<by.length;v++){
   const ps=by[v];maxFactors=Math.max(maxFactors,ps.length);if(ps.length>24)throw Error('subset size exceeds practical budget');
   const all=[1n];for(const q of ps){const end=all.length;for(let i=0;i<end;i++)all.push(all[i]*q)}
   for(const d of all){if(d>=1n<<4000n)continue;const val=valuation2((k+d)&mask),floor=d.toString(2).length-1,m=val-floor;selections++;maxVal=Math.max(maxVal,val);
    if(m>best){best=m;equality=[]}if(m===best&&equality.length<15)equality.push({v,d:String(d),val,floor});
   }
   if(k===1n){stop=v;break}k=(4n*k*k-6n*k+3n)&mask;
 }
 if(stop<0)throw Error('missing fixed point');return {base:String(base),width,stop,nonemptyRows:allRows.length,maxFactors,selections,maxVal,finiteBonus:best,uniformBonus:Math.max(1,best),equality};
}
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
const names=[...new Set(["223","607",...read("../pool-63.json").labels])].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
if(require.main===module)for(const [tag,base] of [["F","1238926361552897"],["P","93461639715357977769163558199606896584051237541638188580280321"]]){const hits=[];for(const f of fs.readdirSync(__dirname).filter(x=>x.startsWith(tag+"-hits-")).sort()){const r=read(f),subset=names.slice(r.first,r.end);assert.deepEqual(cofactorHits(base,subset,4088),r.hits);hits.push(...r.hits)}const check=secondaryBound(base,hits);assert.deepEqual(check,read(tag+"-bound.json"));console.log(tag,check.uniformBonus,check.maxVal,check.selections);}
module.exports={cofactorHits,secondaryBound};
