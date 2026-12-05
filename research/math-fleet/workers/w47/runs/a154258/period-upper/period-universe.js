"use strict";
function gcd(a,b) {while(b) [a,b]=[b,a%b];return a;}
function factors(n) {
 const out=[];
 for(let p=2;p<=Math.floor(n/p);p=p===2?3:p+2) if(n%p===0){
  let e=0; while(n%p===0){n/=p;e++;}out.push([p,e]);
 }
 if(n>1)out.push([n,1]);return out;
}
function universe(D) {
 const m=new Map();let a=0n,b=1n;
 for(let t=1;t<=D;t++){
  [a,b]=[b,a+b];const g=gcd(a,b-1n),v=Number(g);
  if(!Number.isSafeInteger(v)||BigInt(v)!==g)throw Error("use arbitrary precision trial division for this bound");
  for(const [p] of factors(v)) if(p>2&&!m.has(p))m.set(p,t);
 }
 return Array.from(m,([p,t])=>({p,t,fs:Object.fromEntries(factors(t))})).sort((a,b)=>a.p-b.p);
}
function peel(rows) {
 let active=rows.slice();const layers=[];
 for(;;){
  let best=null;
  for(const q of new Set(active.flatMap(r=>Object.keys(r.fs).map(Number)))){
   const hi=Math.max(...active.map(r=>r.fs[q]||0));
   for(let j=(q===2||q===3?2:1);j<=hi;j++){
    const del=active.filter(r=>(r.fs[q]||0)>=j);
    const den=q**(hi-j+1),num=del.reduce((v,r)=>v+2*q**(hi-r.fs[q]),0);
    if(num>=den)continue;
    if(!best || num*best.den<best.num*den || (num*best.den===best.num*den && (del.length>best.del.length || del.length===best.del.length &&(q<best.q||q===best.q&&j<best.j))))best={num,den,del,q,j};
   }
  }
  if(!best)return {core:active,layers};
  const set=new Set(best.del.map(r=>r.p));
  layers.push({prime:best.q,layer:best.j,numerator:best.num,denominator:best.den,removed:Array.from(set)});
  active=active.filter(r=>!set.has(r.p));
 }
}
module.exports={universe,peel};
