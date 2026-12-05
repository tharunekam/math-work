"use strict";

function primesTo(k){const a=[];for(let p=2;p<=k;p++)if(a.every(q=>p%q!==0))a.push(p);return a}
function allShifts(q,H,fixed){
 const f=[0n,1n];while(f.at(-1)<=H)f.push(f.at(-1)+f.at(-2));
 const seen=new Map;
 for(let s=2;s<f.length;s++){for(let t=2;t<f.length;t++){if(fixed&&t!==2)continue;const x=f[s]+f[t]**2n;if(x>H)break;
  if((f[s]%2n||f[t]%2n)&&Number(x%2n)!==q&&!seen.has(String(x)))seen.set(String(x),[s,t])}}
 return [...seen].map(([x,ij])=>[BigInt(x),...ij]).sort((u,v)=>u[0]<v[0]?-1:u[0]>v[0]?1:0)
}
function population(x){let n=0;while(x){x&=x-1n;n++}return n}
function search50(rows,limit=500000){
 const k=50,n=rows.length,full=(1n<<BigInt(n))-1n;
 const primes=primesTo(k), masks=primes.map(p=>{const arr=Array(p).fill(0n);rows.forEach(([x],i)=>arr[Number(x%BigInt(p))]|=1n<<BigInt(i));return arr});
 let nodes=0;
 function go(eligible,pending){
  if(++nodes>limit)throw Error("finite search budget");
  if(population(eligible)<k)return null;
  const act=[];let pivot=-1,best=-1,ranking=null;
  for(const j of pending){const losses=masks[j].map(m=>m&eligible);if(losses.includes(0n))continue;
   act.push(j);const c=losses.map(m=>population(m));const v=Math.min(...c);
   if(population(eligible)-v<k)return null;
   if(v>best||v===best&&losses.length<(ranking||[]).length){
     pivot=j;best=v;ranking=losses.map((mask,r)=>({mask,r,loss:c[r]})).sort((u,v)=>u.loss-v.loss)
   }
  }
  if(!act.length)return eligible;
  const rest=act.filter(i=>i!==pivot);
  for(const {mask}of ranking){const found=go(eligible&~mask,rest);if(found!==null)return found}
  return null;
 }
 const mask=go(full,primes.map((_,i)=>i)),chosen=mask===null?[]:rows.filter((_,i)=>(mask>>BigInt(i))&1n).slice(0,k);
 const excluded=chosen.length?primes.map(p=>{const hit=new Set(chosen.map(([x])=>Number(x%BigInt(p))));for(let r=0;r<p;r++)if(!hit.has(r))return[p,r];throw Error("local obstruction")}):[];
 return{feasible:mask!==null,nodes,chosen:chosen.map(([x,s,t])=>[String(x),s,t]),excluded};
}
function minimalRows(q,H,fixed){
 const rows=allShifts(q,H,fixed);if(!search50(rows).feasible)throw Error("larger input bound");
 let l=0,h=rows.length;while(l+1<h){const m=Math.floor((l+h)/2);if(search50(rows.slice(0,m)).feasible)h=m;else l=m}
 return {inputParity:q,requireT2:fixed,minimalMaximumShift:String(rows[h-1][0]),priorCount:h-1,
  lower:search50(rows.slice(0,l)),upper:search50(rows.slice(0,h))};
}

if(require.main===module){const cases=[];for(const fixed of [false,true])for(const p of [0,1])cases.push(minimalRows(p,fixed?10n**180n:1000000n,fixed));console.log(JSON.stringify(cases,null,2));}
