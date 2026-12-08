"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),path=require("node:path");
function packingData(labels){
 const repeated=[13313,39937],factors=[...new Set([223,607,3967,...labels.map(Number)])].sort((a,b)=>a-b).filter(x=>!repeated.includes(x)),rows=[],excluded=[];
 for(const text of labels){const p=Number(text);let h=p+1,a=0;while(h%2===0){h/=2;a++}for(const m of repeated)while(h%m===0)h/=m;
 const support=[];let square=false;
 for(const t of factors){if(t>h)break;if(h%t)continue;support.push(t);h/=t;if(h%t===0){square=true;while(h%t===0)h/=t}}
 if(p===3967&&h===31)h=1;
 if(h!==1)throw Error('factorization gap for '+p+' at '+h);
 const row={p,w:p.toString(2).length+a,support};if(square)excluded.push(row);else rows.push(row)
 }
 return {rows,excluded};
}
function dual(data,r,minimum=0,excluded=new Set()){
 const rows=data.filter(x=>x.p>minimum&&x.support.every(t=>!excluded.has(t))),keys=[...new Set(rows.flatMap(x=>x.support))].sort((a,b)=>a-b), penalties=new Map(),coeff=rows.map(x=>x.w),by=new Map();
 for(const p of keys)by.set(p,[]);
 rows.forEach((x,i)=>x.support.forEach(p=>by.get(p).push(i)));
 let lambda=0;
 for(let pass=0;pass<100;pass++){
   let changes=0;const ss=[...coeff].sort((a,b)=>b-a);let next=ss[r]??0;next=Math.max(0,next);
   if(next!==lambda){lambda=next;changes++}
   const gain=[];
   for(const p of keys){const prev=penalties.get(p)||0, idx=by.get(p);const vv=idx.map(i=>coeff[i]+prev-lambda).sort((a,b)=>b-a);
     const chosen=Math.max(0,vv[1]??0);const before=prev+vv.reduce((s,x)=>s+Math.max(0,x-prev),0),after=chosen+vv.reduce((s,x)=>s+Math.max(0,x-chosen),0);
     if(after<before)gain.push([before-after,p]);
   }
   gain.sort((a,b)=>b[0]-a[0]||a[1]-b[1]);
   for(const [,p] of gain){const prev=penalties.get(p)||0,idx=by.get(p);const vv=idx.map(i=>coeff[i]+prev-lambda).sort((a,b)=>b-a);const chosen=Math.max(0,vv[1]??0);
     if(chosen===prev)continue;const before=prev+vv.reduce((s,x)=>s+Math.max(0,x-prev),0),after=chosen+vv.reduce((s,x)=>s+Math.max(0,x-chosen),0);if(after>=before)continue;
     for(const i of idx)coeff[i]+=prev-chosen;if(chosen)penalties.set(p,chosen);else penalties.delete(p);changes++
   }
   if(!changes)break;
 }
 const residual=rows.map((x,i)=>[x.p,Math.max(0,coeff[i]-lambda)]).filter(x=>x[1]);
 const upper=r*lambda+[...penalties.values()].reduce((a,b)=>a+b,0)+residual.reduce((a,x)=>a+x[1],0);
 return {cardinality:r,lambda,penalties:[...penalties],residual,upper};
}
function verify(wire,cert,scale){const penalties=new Map(cert.penalties),residual=new Map(cert.residual);for(const [p,x] of [...penalties,...residual])if(!Number.isSafeInteger(x)||x<0)throw Error('invalid multiplier');for(const row of wire)if((cert.lambda+row.support.reduce((s,p)=>s+(penalties.get(p)||0),0)+(residual.get(row.p)||0))<row.w)throw Error('uncovered weight '+row.p);const upper=cert.cardinality*cert.lambda+[...penalties.values(),...residual.values()].reduce((a,b)=>a+b,0);if(upper!==cert.upper)throw Error('wrong objective');return Math.floor(upper/scale);}
function certificate(data,cap23,scale){const rows=data.rows.map(q=>({...q,w:(BigInt(q.p)**BigInt(scale)).toString(2).length+scale*(q.w-q.p.toString(2).length)})),bounds=[];
for(let k=1;k<=25;k++){const x=dual(rows,k),val=verify(rows,x,scale);bounds.push({support:47+k,additional:k,upper:cap23+val,contradiction:cap23+val<3329,dual:x})}
return {scale,possible:rows.length,impossibleSquareCount:data.excluded.length,cap23,required:3329,bounds};}
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const data=packingData(read("pool-50.json").labels);
const result=certificate(data,read("../rank-five-23-regular/complete.json").conditionalCap,64);
if(require.main===module)assert.deepEqual(result,read("packing.json"));
module.exports={packingData,dual,verify,certificate};
