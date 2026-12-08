import {readFileSync} from "node:fs";
import {build,search} from "./seventeen-digit-lifts.mjs";
import {cohort} from "./nineteen-digit-ten-lifts.mjs";

const [sizeArg,mode,file]=process.argv.slice(2);
const size=Number(sizeArg);
const mod=x=>(x%5+5)%5;
const pack=(x,y)=>mod(x)+5*mod(y);
const sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const mul=(a,b)=>pack((a%5)*(b%5)-2*(a/5|0)*(b/5|0),(a%5)*(b/5|0)+(a/5|0)*(b%5));
const norm=a=>mod((a%5)**2+2*(a/5|0)**2);
const inv=a=>Array.from({length:24},(_,i)=>i+1).find(b=>mul(a,b)===1);
const V=Array.from({length:25},(_,i)=>i);
const groups=new Map();
const tests=[];
for(const line of readFileSync(file,'utf8').trim().split(/\r?\n/)){
 if(!line.startsWith("placement "))continue;
 const [mask,...data]=line.split(" ").slice(1).map(Number);
 const old=V.filter(i=>(mask>>i)&1), T=data.slice(0,4), quota=[0,...data.slice(4)];
 if(old.length!==size||new Set(T).size!==4)throw Error("invalid marked support");
 const low=Math.min(...quota.slice(1));
 let a,b;
 outer:for(const u of old)for(const v of old)if(u<v&&quota[norm(sub(v,u))]===low){a=u;b=v;break outer;}
 const delta=sub(b,a),scale=inv(delta),N=norm(delta);
 const chart=p=>mul(sub(p,a),scale);
 const U=old.map(chart).sort((a,b)=>a-b), marked=T.map(chart);
 const B=[0,...[1,2,3,4].map(h=>quota[h*N%5])];
 const added=[0,0,0,0,0];
 for(const u of marked)for(const v of U)if(u!==v)added[norm(sub(u,v))]++;
 for(const u of marked)for(const v of marked)if(u<v)added[norm(sub(u,v))]++;
 const id=B.join()+"/"+U.join();
 if(!groups.has(id))groups.set(id,{B,U,capacities:new Map()});
 groups.get(id).capacities.set(added.join(),added);
}
function deficit(counts,m,threshold){
 if(counts.length>m)return Infinity;
 if(counts.length===m)return counts.reduce((s,f)=>s+Math.max(0,threshold-f),0);
 function distribute(i,left){
  if(i===counts.length)return left===0?0:Infinity;
  let best=Infinity;for(let g=1;g<=left-(counts.length-i-1);g++)
   best=Math.min(best,Math.max(0,g*threshold-counts[i])+distribute(i+1,left-g));
  return best;
 }
 return distribute(0,m);
}
const table=build(mode),catalogues=new Map(),stats={nodes:0};
let visits=0,rejected=0,possible=0;
const samples=[];
for(const {B,U,capacities} of groups.values()){
 const key=B.join();
 if(!catalogues.has(key))catalogues.set(key,cohort(B,size,mode));
 const support=new Set(U);
 for(const {palette} of catalogues.get(key).feasible)search(table,mode,palette,mode==="ring"?"any":"nonaffine",stats,size,null,support,P=>{
  visits++;const frequencies=Array(25).fill(0);
  for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)frequencies[table[P[i]][P[j]]]++;
  const banks=[1,2,3,4].map(h=>[h,h+5,h+10,h+15,h+20].filter(k=>frequencies[k]));
  let yes=false;
  for(const add of capacities.values()){
   const max=banks.map((codes,k)=>{
    const fs=codes.map(code=>frequencies[code]);
    for(let m=B[k+1];m>=2;m--)if(deficit(fs,m,size+5)<=add[k+1])return m;
    return 0;
   });
   if(max.every(m=>m>=2)&&max.reduce((a,b)=>a+b,0)>=(size===25?11:9)){yes=true;break;}
  }
  if(yes){possible++;if(samples.length<5)samples.push({B,U,P,banks});}else rejected++;
 });
}
console.log(JSON.stringify({size,mode,supportBudgetGroups:groups.size,portfolios:[...catalogues].map(([k,c])=>[k,c.feasible.length]),visits,rejected,possible,samples},null,2));
