"use strict";
function conditionalFiber(p0, mode, core, q=37){
 const p=BigInt(p0),b=2*mode*core,T=b*q,f=[0n,1n];
 for(let i=2;i<T+2;i++)f[i]=(f[i-1]+f[i-2])%p;
 if(f[T]!==0n||f[T+1]!==1n)throw Error("incorrect primitive period");
 const sq=f.map(x=>x*x%p);
 function cell(values){
  const count=new Map(),diff=new Set();
  for(const x of values)count.set(x,(count.get(x)||0)+1);
  const distinct=[...count.keys()];
  for(let i=0;i<distinct.length;i++)for(let j=0;j<i;j++){
    const a=distinct[i]>distinct[j]?distinct[i]-distinct[j]:distinct[j]-distinct[i];
    diff.add(a<p-a?a:p-a);
  }
  return {count,diff,max:Math.max(...count.values())};
 }
 const ord=[],inc=new Map();
 for(let a=0;a<b;a+=2){
  if(mode===3&&a%3===0)continue;
  const c=cell(Array.from({length:q},(_,i)=>f[a+i*b]));
  for(const v of c.diff){let l=inc.get(v);if(!l)inc.set(v,l=[]);l.push(ord.length);}
  ord.push({a,count:c.count,max:c.max});
 }
 const best=Array.from({length:2},()=>Array(6).fill(0)),where=best.map(x=>x.map(()=>null));
 const seen=new Int32Array(ord.length).fill(-1);
 let direct=0,total=0,overlap=0;
 for(let t=0;t<b;t++){
  const c=cell(Array.from({length:q},(_,i)=>sq[t+i*b]));
  for(const v of c.diff){const arr=inc.get(v);if(!arr)continue;overlap++;for(const a of arr)seen[a]=t;}
  for(let j=0;j<ord.length;j++){
   const o=ord[j];let high=o.max*c.max;total++;
   if(seen[j]===t){direct++;const sums=new Map();
    for(const [x,u] of o.count)for(const [y,v] of c.count){let s=x+y;if(s>=p)s-=p;
     const k=(sums.get(s)||0)+u*v;sums.set(s,k);if(k>high)high=k;}}
   for(let h=0;h<2;h++)if((o.a-2-2*h)%(mode===1?2:6)===0)for(let phase=0;phase<6;phase++)if((t-phase)%(mode===1?2:6)===0&&high>best[h][phase]){
     best[h][phase]=high;where[h][phase]=[o.a,t];
   }
  }
 }
 if(best.flat().some(x=>x<=0||x>q*q))throw Error("missing phase");
 return {prime:String(p),core,mode,q,phase_maxima:best,extremal_cells:where,cells:total,direct_cells:direct,matched_squared_differences:overlap};
}
if(typeof module!=="undefined")module.exports={conditionalFiber};
