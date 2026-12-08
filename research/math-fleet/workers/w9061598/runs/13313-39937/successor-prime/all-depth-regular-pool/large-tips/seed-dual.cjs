"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {seed}=require("../../replay-rank-five-2p50.cjs");
function candidateGraph(labels){
 const marks=[13313n,39937n,1238926361552897n],raw=labels.map(BigInt),roots=[223n,607n,3967n],allFactors=[...new Set([...roots,...raw])].sort((a,b)=>a<b?-1:1);
 const one=1n;let D=one;function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 for(const t of allFactors){if(gcd(D,t)!==one||marks.some(m=>gcd(t,m)!==one))throw Error("non-coprime simple factor");D*=t}
 const permanent=new Set(roots.map(String)),candidates=[],rejections={square:0,unreachable:0};
 for(const q of raw){if(q<=3967n)continue;let h=q+1n,a=0,M=one;
   while(!(h&one)){h>>=one;a++}for(const m of marks)while(h%m===0n){h/=m;M*=m}
   const support=[];let square=false;
   for(const t of allFactors){if(t>h)break;if(h%t!==0n)continue;support.push(t);h/=t;while(h%t===0n){h/=t;square=true}}
   if(h!==one)throw Error("unrecognized successor factor of "+q);if(square){rejections.square++;continue}
   if(support.reduce((x,y)=>x*y,one)*(one<<BigInt(a))*M!==q+one)throw Error("incorrect decomposition");
   if(support.some(t=>!permanent.has(String(t)))){rejections.unreachable++;continue}
   if(support.some(t=>t>=q))throw Error("cycle");
   permanent.add(String(q));
   const weight=128*a+(M===one?0:(M**64n).toString(2).length);
   candidates.push({q:String(q),a,M:String(M),support:support.map(String),weight});
 }
 return {roots,candidates};
}
function seedTipBudgets(labels,seeds){
 const {candidates,roots}=candidateGraph(labels),id=new Map(roots.map((p,i)=>[String(p),i+1])),names=['',...roots.map(String),...candidates.map(x=>x.q)];
 for(let i=4;i<names.length;i++)id.set(names[i],i);const n=names.length,data=[null,null,null,null,...candidates];
 const ss=data.map(x=>x?x.support.map(t=>id.get(t)):[]);
 const begin=names.findIndex((p,i)=>i>=4&&BigInt(p)>=2n**24n-1n);
 const result=[],beta=[3,5,7,19,31,223,607,3967].map(p=>{let a=0;for(let h=p+1;h%2===0;h/=2)a++;return a}).reduce((x,y)=>x+y,0);
 for(let index=0;index<seeds.length;index++){const row=seeds[index];if(row[0]!==3967)throw Error('bad compulsory root');const tips=new Set([1,2,3]);let val=beta;
   for(const p of row.slice(1)){const j=id.get(String(p));if(j===undefined)throw Error('invalid seed label');val+=data[j].a;
     for(const t of ss[j]){if(!tips.delete(t))throw Error('missing low factor in seed '+index)}tips.add(j)}
   const tipProduct=[...tips].reduce((a,i)=>a*BigInt(names[i]),1n),fixed=989+val+tipProduct.toString(2).length;
   const possible=new Uint8Array(n),freq=new Int32Array(n);for(const t of tips)possible[t]=1;let number=0;
   for(let j=begin;j<n;j++)if(ss[j].every(t=>possible[t])){possible[j]=1;number++;for(const t of ss[j])freq[t]++}
   const orientations=[];
   for(let mode=0;mode<9;mode++){const credit=new Int32Array(n);let total=0;
     for(let j=n-1;j>=begin;j--){if(!possible[j])continue;const amount=data[j].weight+credit[j],u=ss[j];
       if(!u.length){total+=amount;continue}
       let missing=amount-u.reduce((s,t)=>s+credit[t],0);if(missing<=0)continue;
       if(mode===7||mode===8){let remaining=missing;const order=mode===7?u:[...u].reverse();for(let k=0;k<order.length;k++){const z=Math.floor(remaining/(order.length-k));credit[order[k]]+=z;remaining-=z}continue}
       let t;
       if(mode===0)t=u.at(-1);else if(mode===1)t=u[0];else if(mode===2||mode===3)t=u.reduce((x,y)=>(mode===2?freq[x]>freq[y]:freq[x]<freq[y])?x:y);
       else if(mode===4||mode===5)t=u.reduce((x,y)=>(mode===4?credit[x]>credit[y]:credit[x]<credit[y])?x:y);
       else t=u.reduce((x,y)=>freq[x]*(1+credit[x])>freq[y]*(1+credit[y])?x:y);
       credit[t]+=missing;
     }
     let checkSum=0;for(let j=begin;j<n;j++){if(!possible[j])continue;const demand=data[j].weight+credit[j],u=ss[j];if(!u.length)checkSum+=demand;else if(u.reduce((s,t)=>s+credit[t],0)<demand)throw Error('uncovered hyperedge '+j)}
     if(checkSum!==total)throw Error('incorrect root credit');for(const t of tips)total+=credit[t];orientations.push(total);
   }
   const bound=fixed+Math.ceil(Math.min(...orientations)/64);
   result.push({index,valuation:val,tipProduct:String(tipProduct),fixed,possible:number,orientations,bound});
 }
 const high=Math.max(...result.map(x=>x.bound));return {seeds:result.length,upper:high,required:3329,above:result.filter(x=>x.bound>=3329).length,worst:result.filter(x=>x.bound===high).map(x=>x.index),result};
}
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
if(require.main===module)for(const b of [59,60,61,62,63]){const out=seedTipBudgets(read("pool-"+b+".json").labels,seed.kept);assert.deepEqual(out,read("seed-dual-"+b+".json"));console.log(b,out.upper,out.above);}
module.exports={seedTipBudgets};
