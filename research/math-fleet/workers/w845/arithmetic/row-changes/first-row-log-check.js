"use strict";
// Raw row f(0)=1 with f(n+period)=phase*f(n) for n>=preperiod.
// The other eight rows remain arbitrary. The output has a free sign
// at every odd p_9(n) and is zero at every even p_9(n).
const MOD=1000003;
const norm=x=>(x%MOD+MOD)%MOD;
function precompute(N,maxLocal=19) {
 const odds=new Uint8Array(N+1);odds[0]=1;
 for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)odds[n]^=odds[n-k];
 const sites={2:[1,11,13,17,19],3:[1,11,13,17,19],5:[1,5,11,13,17,19],7:[1,7,11,13,17,19]};
 const tables={},paths={2:"",3:"",5:"",7:""},events=new Map();
 for(const k of [2,3,5,7])tables[k]=sites[k].map(()=>new Set());
 const values=Array.from({length:maxLocal+1},()=>new Set()),a=[1],u=[0];
 function init(n){
   let drift=0;for(let j=1;j<n;j++)drift-=a[j]*u[n-j];
   for(const s of [-1,1]){
     a[n]=s;u[n]=norm(drift+n*s);values[n].add(u[n]);
     const saved=[];
     for(const k of [2,3,5,7]){
       const i=sites[k].indexOf(n);if(i<0)continue;
       const before=paths[k],v=before+(i?",":"")+(k*u[n]%MOD);
       paths[k]=v;tables[k][i].add(v);saved.push([k,before]);
     }
     if(n<maxLocal)init(n+1);
     for(const [k,before] of saved)paths[k]=before;
   }
 }
 init(1);
 for(const k of [2,3,5,7])sites[k].forEach((j,i)=>{
   if(j<=maxLocal)events.set(j*k,{k,i,t:tables[k][i]});
 });
 const local=Array(N+1).fill(null);
 for(let n=1;n<=N;n++){
   const divisors=[];for(let k=2;k<=9;k++)if(n%k===0)divisors.push(k);
   if(divisors.some(k=>n/k>maxLocal))continue;
   divisors.sort((k,l)=>values[n/k].size-values[n/l].size);
   let sum=new Set([0]);
   for(const k of divisors){
     const vals=values[n/k],next=new Set();if(vals.size*sum.size>150000){sum=null;break;}
     for(const s of sum)for(const t of vals)next.add((s+k*t)%MOD);
     sum=next;
   }
   local[n]=sum;
 }
 return {odds,local,events};
}
function runPeriod(table,req) {
 const {period,phase,N,preperiod=0,initial="",cap=20000000,stop=10}=req;
 if(!Number.isInteger(period)||period<1||Math.abs(phase)!==1||!Number.isInteger(preperiod)||preperiod<0||
    N>table.odds.length-1||N<1||!Number.isSafeInteger(cap)||cap<1)throw Error("invalid input");
 const a=new Int8Array(N+1),c=new Int8Array(N+1),f=new Int32Array(N+1),g=new Int32Array(N+1);
 const keys={2:"",3:"",5:"",7:""},counts=Array(N+1).fill(0),hits=[];
 a[0]=c[0]=1;let visits=0,complete=true;
 function recur(n) {
   if(++visits>cap){complete=false;return;}
   let fc=0,cc=0;for(let j=1;j<n;j++){fc-=a[j]*f[n-j];cc-=c[j]*g[n-j];}
   const expected=n>=period+preperiod?phase*a[n-period]:0;
   const hold=n<=initial.length?(initial[n-1]==="+"?1:-1):0;
   if(expected&&hold&&expected!==hold)return;
   const forced=expected||hold;
   for(let t=forced||-1;t<=(forced||1);t+=2){
     a[n]=t;f[n]=norm(fc+n*t);
     for(let v=table.odds[n]?-1:0;v<=(table.odds[n]?1:0);v+=2){
       c[n]=v;g[n]=norm(cc+n*v);const r=norm(g[n]-f[n]);
       if(table.local[n]&&!table.local[n].has(r))continue;
       const z=table.events.get(n);let before;
       if(z){
         before=keys[z.k];const key=before+(z.i?",":"")+r;
         if(!z.t.has(key))continue;keys[z.k]=key;
       }
       ++counts[n];
       if(n===N){
         hits.push({first:Array.from(a.slice(1),x=>x===1?"+":"-").join(""),
                    output:Array.from(c.slice(1),x=>x===1?"+":x===-1?"-":"0").join("")});
         if(hits.length>=stop)complete=false;
       }else recur(n+1);
       if(z)keys[z.k]=before;
       if(!complete)return;
     }
   }
 }
 recur(1);
 return {req,visits,complete,counts,hits};
}
module.exports={precompute,runPeriod};
