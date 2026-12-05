// Run: node two-weighted-exceptions.mjs two-exception-census.json two-exception-trimmed-boxes.json
import {readFileSync} from 'node:fs';
const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,qs=[2,3,5,7];
function work(census,previous){
 const lower=census.survival.map(BigInt),ids=Array.from({length:16},(_,m)=>qs.map((_,i)=>i).filter(i=>m>>i&1)),mu=Array(16).fill(S),cache=new Map,geoms=new Map;
 for(let m=1;m<16;m++)for(const i of ids[m])mu[m]=mu[m]*lower[i]/S;
 function upper(h,p,bin){if(h===1)return S;const k=h+'|'+Number(bin);let geo=geoms.get(k);
 if(geo===undefined){let a=0n,b=16n*S;const H=BigInt(h)**4n,t=(bin?3456n:864n)*S**3n;while(a+1n<b){const x=(a+b)/2n;if(x**3n*H>=t)b=x;else a=x}geo=b;geoms.set(k,geo)}
 const lin=ceil(2n*S,BigInt(h)),chr=ceil(48n*S,BigInt(p)),c=geo>chr?geo:chr;return lin<c?lin:c;
 }
 function entry(n){if(cache.has(n))return cache.get(n);let temp=n;const e=[];for(const p of qs){let k=0;while(temp%p===0){temp/=p;k++}e.push(k)}if(temp!==1)throw Error('factor');
 const lo=(e[1]?6:2)*n,delta=[Math.max(0,e[0]-1),...e.slice(1)],p=e[0]===0?lo+1:lo/2-1;
 const H=delta.map((x,i)=>qs[i]**x),caps=ids.map(js=>upper(js.reduce((z,i)=>z*H[i],1),p,js.includes(0)&&delta[0]>0));
 const ent={n,e,delta,H,p,caps};cache.set(n,ent);return ent;
 }
 function sqrtUp(x){let a=0n,b=S;while(a+1n<b){const m=(a+b)/2n;if(m*m>=x*S)b=m;else a=m}return b}
 function price(e){
  if(e.best)return e.best;
  let upper=S,mark=['trivial'];for(let m=1;m<16;m++){const c=ceil(e.caps[m]*S,mu[m]);if(c<upper){upper=c;mark=['density',m]}}
  const sizes=ids.map(js=>js.reduce((a,i)=>a*BigInt(e.H[i])**2n/(i===0&&e.H[0]>1?2n:1n),1n));
  for(let u=1;u<16;u++)for(let v=1;v<16;v++)if((u&v)===0){
   function pair(ku,kv){const U=sizes[u]*mu[u],V=sizes[v]*mu[v],w=ceil(BigInt(ku)*S*S,U),z=ceil(BigInt(kv)*S*S,V);
    if(w>=S||z>=S)return S;return w+ceil((S-w)*z,S)}
   const ordinary=pair(1,4);
   const hasStab=(u&1)!==0&&e.H[0]>1,negPossible=(v&1)!==0&&e.H[0]>=4;
   const special=pair(hasStab?2:1,negPossible?4:2),both=ordinary>special?ordinary:special;
   const c=sqrtUp(both);if(c<upper){upper=c;mark=['weighted',u,v]}}
  e.best={upper,mark};return e.best
 }
 const left=[],excluded=[];for(const [a,b] of previous.admitted){const x=price(entry(a)),y=price(entry(b));if(x.upper+y.upper<S)excluded.push([a,b,x.mark,y.mark]);else left.push([a,b])}
 const summary=xs=>[xs.length,xs.reduce((a,z)=>Math.max(a,z[0]),0),xs.reduce((a,z)=>Math.max(a,z[1]),0)];
 return {input:previous.all[0],excluded:excluded.length,all:summary(left),with_seven:summary(left.filter(([a])=>a%7===0)),without_seven:summary(left.filter(([a])=>a%7)),excluded_examples:excluded.slice(0,30),admitted:left};
}
const fs=process.argv.slice(2).map(s=>JSON.parse(readFileSync(s,'utf8')));console.log(JSON.stringify(work(...fs),null,2));
