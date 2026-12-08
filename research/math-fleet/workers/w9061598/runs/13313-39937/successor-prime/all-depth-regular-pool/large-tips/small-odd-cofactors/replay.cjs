"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function nearPowerShard(labels,first,end,coefficientBound){
 const ps=[...new Set(['223','607',...labels])].map(BigInt),limit=BigInt(coefficientBound),tables=Array.from({length:end-first},()=>new Map());let factorHits=0;
 function power(b,e,n){let v=1n;for(;e;e>>=1n){if(e&1n)v=v*b%n;b=b*b%n}return v}
 for(const q of ps){if(q<3n||!(q&1n))throw Error('bad odd generator');let r=power((q+1n)/2n,BigInt(first),q);
   for(let at=0;at<tables.length;at++){
     if(r<=limit){let x=r;if(!(x&1n))x+=q;const tbl=tables[at];for(;x<=limit;x+=2n*q){const t=Number(x),v=tbl.get(t)||1n;tbl.set(t,v*q);factorHits++}}
     r=(r+(r&1n?q:0n))>>1n;
   }
 }
 const rows=[];let total=0,matches=0;for(let i=0;i<tables.length;i++){const m=first+i,table=tables[i],power=1n<<BigInt(m),solutions=[];let maxBits=0;
   for(const [t,v] of table){if((BigInt(t)*power-1n)%v!==0n)throw Error('factor product invariant');const j=v.toString(2).length;if(j>maxBits)maxBits=j;if(v===BigInt(t)*power-1n)solutions.push({t,d:String(v)})}
   rows.push({m,hits:table.size,maxBits,solutions});total+=table.size;matches+=solutions.length;
 }
 return {first,end,coefficientBound,labels:ps.length,factorHits,supportedCandidates:total,matches,rows};
}
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
const labels=read("../pool-63.json").labels;
if(require.main===module)for(const f of fs.readdirSync(__dirname).filter(x=>/^powers-/.test(x))){const r=read(f);assert.deepEqual(nearPowerShard(labels,r.first,r.end,r.coefficientBound),r);console.log(f,r.factorHits,r.matches);}
module.exports={nearPowerShard};
