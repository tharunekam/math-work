import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
function allPeriods(models){
  const memo={}; const fib=(n,p)=>{let a=0n,b=1n;for(const bit of n.toString(2)){const c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;if(bit==="0"){a=c;b=d}else{a=d;b=(c+d)%p}}return [a,b]};
  for(const [m,model] of Object.entries(models.cases))for(const key of model.ps){if(key in memo){if(6*Number(m)%memo[key])throw Error("period catalog mismatch");continue}const p=BigInt(key);let n=6*Number(m),z=n;const good=k=>{const [a,b]=fib(k,p);return a===0n&&b===1n};if(!good(n))throw Error("period bound "+p);const fs=[];for(let q=2;q*q<=z;q++)if(z%q===0){fs.push(q);while(z%q===0)z/=q}if(z>1)fs.push(z);for(const q of fs)while(n%q===0&&good(n/q))n/=q;memo[key]=n;}
  return memo;
}
function commonPhaseBounds(periods,cutoff){
 const cells=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]],out={};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const [key,T] of Object.entries(periods)){
  const d=T/gcd(T,6);if(d>cutoff)continue;const p=BigInt(key),F=[0n,1n];for(let i=2;i<=6*d+6;i++)F.push((F[i-1]+F[i-2])%p);
  const caps=cells.map(block=>{const table=new Map;let cap=0;for(const [a,b] of block){const A=new Map,B=new Map;for(let u=0;u<d;u++){const x=F[a+6*u],y=F[b+6*u]**2n%p;A.set(x,(A.get(x)||0)+1);B.set(y,(B.get(y)||0)+1)}
    for(const [x,i] of A)for(const [y,j] of B){const v=(x+y)%p,n=(table.get(v)||0)+i*j;table.set(v,n);if(n>cap)cap=n;}}
  return cap;});out[key]={d,caps};
 }return out;
}
function commonCensus(q,model,periods,small){
 const gcd=(a,b)=>b?gcd(b,a%b):a,rt=x=>{let k=BigInt(Math.floor(Number(x)**(1/3)));while((k+1n)**3n<=x)k++;while(k**3n>x)k--;return k;};
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 const analytic=(T,p)=>{const d=BigInt(T/gcd(T,6)),h=BigInt(T/gcd(T,2)),g=gcd(Number(h),2);
  const cap=min(2n*h,max(rt(864n*BigInt(g*g)*h*h),48n*h*h/p));
  return {d:Number(d),caps:(T%3===0?[min(6n*d,cap),min(4n*d,cap)]:[4n*cap,4n*cap]).map(Number)};
 };
 const rows={};
 for(const [m,case_] of Object.entries(model.cases)){
  const M=BigInt(m),total=4n*M*M,sums=[0n,0n],pieces={};
  const add=(key,col,n)=>{const d=BigInt(col.d),factor=BigInt(n)*(M/d)**2n;if(M%d)throw Error("nondivisor");const values=col.caps.map(x=>BigInt(x)*factor);for(let j=0;j<2;j++)sums[j]+=values[j];pieces[key]=values.map(String);};
  for(const p of case_.ps)add(p,small[p]||analytic(periods[p],BigInt(p)),1);
  for(const i of q.cases[m].groups){const g=model.parts[i];if(g.free)add('T'+g.true_period,analytic(g.true_period,BigInt(g.min_bound+1)),g.free);}
  rows[m]={m:+m,sums:sums.map(String),total:String(total),pieces};
 }
 return rows;
}
function jointLegal(K,parity,ps,branch,cache){
 const pts=[];for(let s=0;s<6*K;s+=2)for(let t=0;t<6*K;t+=2){const x=Number(s%3!==0),y=Number(t%3!==0);if((x||y)&&(x+y)%2!==parity)pts.push([s,t]);}const ids=Array.from({length:pts.length},(_,i)=>i),cols={};
 for(const k of ps){const p=BigInt(k),T=cache[k],F=[0n,1n];for(let i=2;i<=6*K+6;i++)F.push((F[i-1]+F[i-2])%p);
 const labels=new Map,entries=new Uint32Array(ids.length);let t=0;
 for(let h=0;h<pts.length;h++){const [i,j]=pts[h],z=(F[i]+F[j]**2n)%p;let id=labels.get(z);if(id===undefined){id=t++;labels.set(z,id)}entries[h]=id;}
 cols[k]={entries,width:t};}
 let leaves=0,bound=ids.length;
 const keep=ps.filter(k=>!branch.includes(k));
 function go(rows,depth){
 if(depth<branch.length){const c=cols[branch[depth]];for(let z=0;z<c.width;z++){const next=[];for(const i of rows)if(c.entries[i]!==z)next.push(i);go(next,depth+1)};return;}
 ++leaves;let left=rows.length;for(const k of keep){const c=cols[k],counts=new Uint32Array(c.width);let cap=0;for(const i of rows){const f=++counts[c.entries[i]];if(f>cap)cap=f;}left-=cap;}
 if(left<bound)bound=left;
 }
 go(ids,0);return{K,parity,ps,branch,leaves,survivors:bound,total:ids.length};
}
function ternaryTail(exactGroups,until=64){
 const D=1n<<80n,ceil=(a,b)=>(a+b-1n)/b,ilog=n=>BigInt(n.toString(2).length-1),rt=x=>{let lo=0n,hi=1n;while(hi**3n<=x)hi*=2n;while(lo+1n<hi){let m=(lo+hi)/2n;if(m**3n<=x)lo=m;else hi=m;}return lo;};
 const ns={},rows=[];
 for(let j=11;j<=until;j++)for(let a=0;a<3;a++){const h=(2n**BigInt(a))*(3n**BigInt(j+1)),T=2n*h,g=a===0?1n:2n,c=rt(864n*g*g*h*h),k=String(T);
  let n,charge,method,geom,rec;
  if(exactGroups[k]){const G=exactGroups[k];n=BigInt(G.primes.length+G.free);if(G.primes.length)throw Error("unexpected extracted primes");const b=48n*h*h/BigInt(G.min_bound+1);charge=ceil(9n*D*n*(b>c?b:c),4n*h*h);method="verified-catalog";}
  else {const exponent=(a===0?2n:1n)*h/3n,ell=ilog(h-1n);n=(10n+7n*exponent)/(10n*ell);const harm10=10n+7n*(ilog(n)+1n);
   geom=ceil(9n*D*n*c,4n*h*h);rec=ceil(9n*48n*D*(3n*h-1n)*harm10,4n*2n*h*(h-1n)*10n);charge=geom+rec;method="primitive-and-harmonic";}
  rows.push({j,a,T:k,count:String(n),method,charge:String(charge),geometric:geom===undefined?null:String(geom),reciprocal:rec===undefined?null:String(rec)});ns[a]=(ns[a]||0n)+charge;
 }
 if(until!==64)throw Error("fixed remainder");
 const remainder=ceil(4000n*D,3n**22n),sum=Object.values(ns).reduce((a,b)=>a+b,0n)+remainder;
 return {den:String(D),layers:rows,subtotals:Object.values(ns).map(String),remainder:String(remainder),bound:String(sum)};
}
function certify(input){
 const {M,base,first_tail}=input;
 const model={cases:{[M]:{ps:base.ps}},parts:base.groups};
 const quota={cases:{[M]:{groups:base.groups.map((_,i)=>i)}}};
 const periods=allPeriods(model),small=commonPhaseBounds(periods,96);
 const sums=commonCensus(quota,model,periods,small)[M];
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const core=base.ps.filter(p=>36%(periods[p]/gcd(periods[p],6))===0);
 const groups=Object.fromEntries(first_tail.map(g=>[g.true_period,g]));
 const tail=ternaryTail(groups);
 const receipt=[0,1].map(parity=>{
   const r=jointLegal(36,parity,core,["3","17","19","53"],periods);
   const outside=BigInt(sums.sums[parity])-core.reduce((acc,p)=>acc+BigInt(sums.pieces[p][parity]),0n);
   const baseSurvival=BigInt(r.survivors)*BigInt(sums.total)/BigInt(r.total)-outside;
   const total=BigInt(sums.total),den=BigInt(tail.den);
   const numerator=baseSurvival*den-total*BigInt(tail.bound);
   assert(numerator*10000n>BigInt(parity?888:110)*total*den);
   assert.equal(String(baseSurvival),input.expected.core[parity].survive);
   return {...r,base_survivors:String(baseSurvival),base_total:String(total),outside:String(outside),
     uniform_numerator:String(numerator),uniform_denominator:String(total*den)};
 });
 assert.equal(tail.bound,input.expected.tail);
 return {M,recognized:base.ps.length,core,high_tail:tail,parities:receipt};
}
const input=JSON.parse(readFileSync(new URL("./core-input.json",import.meta.url),"utf8"));
console.log(JSON.stringify(certify(input),null,2));
