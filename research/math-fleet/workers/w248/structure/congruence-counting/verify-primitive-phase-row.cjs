'use strict';
const {signedSpectrum}=require('./primitive-phase-row-traversal.cjs');
function direct(n){
 const mod=x=>(x%n+n)%n,pack=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 const I=pack(1,0,0,1),dist=new Map([[I,0]]),ranks=[1];let front=[I];
 function decode(x){const d=x%n;x=(x-d)/n;const c=x%n;x=(x-c)/n;const b=x%n;return [(x-b)/n,b,c,d];}
 for(let r=1;;r++){
  const next=[];for(const key of front){const [a,b,c,d]=decode(key);
   for(const y of [pack(b,mod(-a),d,mod(-c)),pack(mod(-b),a,mod(-d),c),pack(a,mod(b+a),c,mod(d+c)),pack(a,mod(b-a),c,mod(d-c))]){
    if(dist.has(y))continue;dist.set(y,r);next.push(y);
   }
  }
  if(!next.length)break;ranks.push(next.length);front=next;
 }
 return {ranks,terminal:front.sort((a,b)=>a-b).map(decode),circle:Array.from({length:n},(_,k)=>[dist.get(pack(1,k,0,1)),dist.get(pack(n-1,mod(-k),0,n-1))])};
}
function verify(ns=[33,34,35,36,37,39,41,43,48,60,61,64,65]){
 const records=[];for(const n of ns){const a=direct(n),b=signedSpectrum(n);
  if(JSON.stringify(a.ranks)!==JSON.stringify(b.signed)||JSON.stringify(a.terminal)!==JSON.stringify(b.terminal)||a.circle.some(([p,m],i)=>p!==b.translation_distances[i]||m!==1+b.rotated_translation_distances[i]))throw Error('direct signed discrepancy at '+n);
  records.push({n,order:b.order,signed:b.signed,terminal:b.terminal,cyclicDistancesCompared:2*n});
 }return records;
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify,direct};
