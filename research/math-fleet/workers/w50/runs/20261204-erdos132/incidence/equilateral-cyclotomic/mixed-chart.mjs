const gcd = (a,b) => b ? gcd(b,a%b) : a;
const lcm = (a,b) => a/gcd(a,b)*b;
const mod = (a,n) => (a%n+n)%n;
const phi = n => Array.from({length:n},(_,i)=>i).filter(i=>gcd(i,n)===1).length;
const primes = n => {const out=[]; for(let p=2;p*p<=n;p++) if(n%p===0){
  out.push(p); while(n%p===0)n/=p} if(n>1)out.push(n);return out};
const S=10n**30n, Z=1000000000;
function atanInv(v) {
  const a=BigInt(v); let P=a,sum=0n;
  for(let k=0;k<50;k++) {sum+=BigInt(1-2*(k%2))*S/(BigInt(2*k+1)*P); P*=a*a}
  return sum;
}
const pi=16n*atanInv(5)-4n*atanInv(239);
const cosCache=new Map();
function cosine(a,n) {
  a=mod(a,n);a=Math.min(a,n-a);
  const g=gcd(n,a);a/=g;n/=g; const key=a+'/'+n;
  if(cosCache.has(key))return cosCache.get(key);
  const X=2n*BigInt(a)*pi/BigInt(n);let term=S,total=S;
  for(let k=1;k<=32;k++){term=term*X*X/(S*S*BigInt(2*k*(2*k-1)));total+=k%2?-term:term}
  const val=Number(total*BigInt(Z)/S);cosCache.set(key,val);return val;
}
const PH=new Map();
function cyclo(n){if(PH.has(n))return PH.get(n);
 let p=Array(n+1).fill(0);p[n]=1;p[0]=-1;
 for(let v=1;v<n;v++)if(n%v===0){const q=cyclo(v),out=Array(p.length-q.length+1).fill(0);
   for(let j=out.length-1;j>=0;j--){const c=p[j+q.length-1];out[j]=c;
   if(c)for(let i=0;i<q.length;i++)p[j+i]-=c*q[i]}
   if(p.some(x=>x!==0))throw Error('inexact cyclotomic division');p=out;}
 PH.set(n,p);return p;
}

function pairCensus(){ const n=120,P=cyclo(n).map(BigInt),degree=P.length-1,units=Array.from({length:n},(_,k)=>k).filter(k=>gcd(k,n)===1);
 const zero=()=>Array(degree).fill(0n), one=zero(); one[0]=1n;
 const plus=(a,b)=>a.map((v,i)=>v+b[i]), minus=(a,b)=>a.map((v,i)=>v-b[i]);
 function reduce(v) {
   for(let j=v.length-degree-1;j>=0;j--)if(v[j+degree]){
     const t=v[j+degree];for(let k=0;k<=degree;k++)v[j+k]-=t*P[k];
   }
   return v.slice(0,degree);
 }
 function times(a,b){const v=Array(2*degree-1).fill(0n);
   for(let i=0;i<degree;i++)if(a[i])for(let j=0;j<degree;j++)if(b[j])v[i+j]+=a[i]*b[j];
   return reduce(v);
 }
 const basis=Array.from({length:n},(_,k)=>{const a=Array(Math.max(k+1,degree)).fill(0n);a[k]=1n;return reduce(a)});
 function auto(a,h){const v=zero();for(let i=0;i<degree;i++)if(a[i]){
   const w=basis[(i*h)%n]; for(let j=0;j<degree;j++)if(w[j])v[j]+=a[i]*w[j];
 }return v;}
 const gg=(a,b)=>b?gg(b,a%b):a<0n?-a:a;
 function normFraction(A,k) {
   if(k===0n)throw Error('zero denominator');
   const g=A.reduce((a,x)=>gg(a,x),k);const s=k<0n?-g:g;
   return {v:A.map(a=>a/s),d:k/s};
 }
 const quot=(a,b)=>{let c=one;for(const h of units)if(h!==1)c=times(c,auto(b,h));
   const N=times(b,c); if(N.slice(1).some(x=>x))throw Error('nonrational norm');
   return normFraction(times(a,c),N[0]);
 };
 const diff=(a,b)=>normFraction(a.v.map((x,i)=>x*b.d-b.v[i]*a.d),a.d*b.d);
 const rec=a=>quot(one.map(x=>x*a.d),a.v);
 const sq=a=>normFraction(times(a.v,auto(a.v,119)),a.d*a.d);
 const key=a=>a.v.join(',')+'/'+a.d, integral=a=>a.d===1n;
 const obs=new Map();
 function add(p,type,desc){const k=key(p),old=obs.get(k); if(!old)obs.set(k,{p,type,desc}); }
 const middle=normFraction(one,2n), smallAngle=(v,n)=>Math.min(mod(v,n),mod(-v,n));
 function circle(a){return normFraction(plus(one,basis[a]),2n)}
 add(circle(60),'anchor','0');add(circle(0),'anchor','1');
 add(middle,'center','1/2');
 for(let a=1;a<120;a++)if(a!==60) {
   add(circle(a),'circle','circle '+a);
   add(normFraction(plus(plus(one,one),plus(basis[a],basis[120-a])),4n),'line','projection '+a);
 }
 for(let b=1;b<60;b++)for(let t=1;t<60;t++){
  const k=60/gcd(60,b);if(k<3||k>5)continue;
  if(!units.every(h=>smallAngle(t*h,60)<smallAngle(b*h,60)))continue;
  for(const a of [mod(b+t,60),mod(b+t,60)+60]){
   const midval=quot(minus(basis[a],basis[mod(2*b-a,120)]),minus(one,basis[2*b]));
   add(normFraction(plus(midval.v,one.map(q=>q*midval.d)),2n*midval.d),'line','finite '+[a,b,t].join(','));
  }
 }
 for(const a of [6,10,18,42,50,54]){
    const z=quot(one,plus(one,basis[2*a]));add(z,'exception','bisector '+a);
    const type=60/gcd(60,a)===6?3:5;
    const orderList=type===3?[2,3,4,5]:[2,3,5];
    for(let j=1;j<120;j++)if(orderList.includes(120/gcd(j,120))){
      const numer=minus(z.v,times(basis[j],auto(z.v,119)));
      const denom=minus(one,basis[j]).map(v=>v*z.d);
      add(quot(numer,denom),'line','exceptional ray '+a+','+j);
    }
 }
 const raw=[...obs.values()], nraw=raw.length;
 const arcCache=new Map();
 function validArch(s) {
  const id=key(s);if(arcCache.has(id))return arcCache.get(id);
  const E=s.v.slice();E[0]-=s.d;
  if(E.every(t=>t===0n)){arcCache.set(id,0);return 0;}
  const error=E.reduce((a,v)=>a+2n*(v<0n?-v:v),0n);
  for(const h of units){
    const val=E.reduce((a,v,i)=>a+v*BigInt(cosine(i*h,120)),0n);
    if(val>error){arcCache.set(id,1);return 1;}
    if(val>=-error)throw Error('arch sign unresolved '+id);
  }
  arcCache.set(id,-1);return -1;
 }
 const directionCache=new Map();
 function angle(dx){const v=dx.v,id=v.join(',');if(directionCache.has(id))return directionCache.get(id);
  let w=auto(v,119);for(let k=0;k<120;k++){
    if(w.every((x,i)=>x===v[i])){directionCache.set(id,k);return k}
    w=reduce([0n,...w]);
  }directionCache.set(id,-1);return -1;
 }
 const compatibleCache=new Map();
 function edgeInfo(p,q) {const dx=diff(p,q);const id=key(dx);if(compatibleCache.has(id))return compatibleCache.get(id);
  const square=sq(dx);const arch=validArch(square);
  let cause='ok';if(arch>0)cause='diameter';
  else if(angle(dx)<0)cause='direction';
  else if(!integral(rec(dx)))cause='reciprocal';
  const info={cause,square:key(square),equal:arch===0};compatibleCache.set(id,info);return info;
 }
 const pool=raw.filter((v,i)=> i<2||[0,1].every(j=>{const e=edgeInfo(v.p,raw[j].p);return e.cause==='ok'&&!e.equal;}));
 const labels=pool.map(w=>[w.type,w.desc]);
 const causeCounts={};
 const edges=pool.map((u,i)=>pool.slice(0,i).map(v=>{
    const e=edgeInfo(u.p,v.p);causeCounts[e.cause]=(causeCounts[e.cause]||0)+1;return e;
 }));
 function allowed(i,j){return edges[Math.max(i,j)][Math.min(i,j)].cause==='ok';}
 const off=pool.map((x,i)=>i).filter(i=>['line','exception'].includes(pool[i].type));
 const on=pool.map((x,i)=>i).filter(i=>pool[i].type==='circle');
 const roots=pool.map((x,i)=>i).filter(i=>i>=2);
 const base=[0,1];const center=pool.findIndex(x=>x.type==='center');
 const metrics=()=>({counts:{},minimum:{},witness:{},rareHistogram:{},calls:0});
 const mixed=metrics(),noCircle=metrics(),branches=[];
 function visit(C,t,stats){
  const {counts,minimum,witness,rareHistogram}=stats;stats.calls++;const s=C.length;
  counts[s]=(counts[s]||0)+1;
  const freq=new Map();for(let i=0;i<s;i++)for(let j=0;j<i;j++){
   const e=edges[Math.max(C[i],C[j])][Math.min(C[i],C[j])];freq.set(e.square,(freq.get(e.square)||0)+1);
  }
  const R=[...freq.values()].filter(q=>q<=s).length,k=s+':'+R;
  rareHistogram[k]=(rareHistogram[k]||0)+1;
  if(minimum[s]===undefined||R<minimum[s]){minimum[s]=R;witness[s]=C.slice();}
  for(let k=0;k<t.length;k++)visit(C.concat(t[k]),t.slice(k+1).filter(j=>allowed(t[k],j)),stats);
 }
 // Designated least noncentral off-circle and least nonreal circle point.
 for(const i of off)for(const j of on)if(allowed(i,j)){
  const tail=roots.filter(k=>allowed0(i,k)&&allowed0(j,k)&&
   (pool[k].type==='circle'?k>j:off.includes(k)?k>i:true));
  branches.push({compulsory:4,sourceIndex:[0,1,i,j,...tail]});
  visit([0,1,i,j],tail,mixed);
 }
 function allowed0(i,j){return i!==j&&allowed(i,j)}
 // With no nonreal circle site, retain the least nonreal exceptional site.
 const ex=roots.filter(j=>pool[j].type==='exception');
 for(const i of ex) {
  const tail=roots.filter(j=>pool[j].type!=='circle'&&allowed0(i,j)&&
    (pool[j].type!=='exception'||j>i));
  branches.push({compulsory:3,sourceIndex:[0,1,i,...tail]});
  visit([0,1,i],tail,noCircle);
 }
 const ids=new Map(); let next=1;
 const matrix=edges.map(row=>row.map(e=>{if(e.cause!=="ok")return 0; if(!ids.has(e.square))ids.set(e.square,next++);return ids.get(e.square);}));
 return {branches,matrix,report:{rawSites:nraw,filteredSites:pool.length,offCount:off.length,circleCount:on.length,center,
   candidateLabels:labels,compatibility:causeCounts,admission:"Anchor spokes strict at all embeddings. Other edges may equal the diameter; no upper-bound exclusion uses strictness there.",
   mixed,noCircle}};
}

import fs from 'node:fs';
import { fileURLToPath } from 'node:url';
import path from 'node:path';

const result=pairCensus();
const here=path.dirname(fileURLToPath(import.meta.url));
const formatted=JSON.stringify(result.report,null,2)+'\n';

if(process.argv.includes('--verify-stock')) {
  const receipt=fs.readFileSync(path.join(here,'mixed-chart.json'),'utf8');
  if(receipt!==formatted)throw Error('Physical receipt mismatch');
  const normalized=result.branches.map((b,row)=>({row,...b}));
  const witness=JSON.stringify(normalized,null,2)+'\n';
  if(witness!==fs.readFileSync(path.join(here,'stock','chart-branches.json'),'utf8'))
    throw Error('Compulsory vertex or candidate-tail mismatch');
  for(let start=0;start<result.branches.length;start+=16) {
    const batch='b'+String(start/16).padStart(2,'0');
    const entries=result.branches.slice(start,start+16).map(({compulsory,sourceIndex})=>{
      const local=sourceIndex.map((i,k)=>sourceIndex.slice(0,k).map(j=>
        result.matrix[Math.max(i,j)][Math.min(i,j)]));
      return '('+compulsory+','+JSON.stringify(local)+')';
    });
    const expected=path.join(here,'stock','MixedChart'+batch.toUpperCase()+'.lean');
    const stored=fs.readFileSync(expected,'utf8');
    const startMark=':= [\n', startAt=stored.indexOf(startMark), endAt=stored.indexOf('\n]\n',startAt);
    if(startAt<0 || endAt<0 || stored.slice(startAt+startMark.length,endAt)!==entries.join(',\n'))
      throw Error('Stock palette matrix differs from direct physical arithmetic: '+expected);
  }
  console.log('Verified exact Q(zeta_120) graph, all 186 branch maps and all twelve stock palette batches.');
}
console.log(formatted);
