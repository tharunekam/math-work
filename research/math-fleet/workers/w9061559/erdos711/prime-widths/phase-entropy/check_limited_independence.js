'use strict';
// Exact finite audit. No Lean or asymptotic verifier.
const assert=require('node:assert/strict');
let state=7119061559n;
const rng=n=>{state=(state*6364136223846793005n+1442695040888963407n)&((1n<<64n)-1n);return Number((state>>32n)%BigInt(n));};
const counters={rationalBounds:0,drawSequences:0,drawExpectation:0,certificateFamilies:0,strictlyCompressed:0,corruptionChecks:0,pairCapacityChecks:0,symmetricSumChecks:0,fieldSeeds:0,fieldCylinderChecks:0,residueCylinderChecks:0,crtChecks:0,failures:0};
const B=BigInt, pow=(a,b)=>B(a)**B(b), choose2=n=>n*(n-1)/2;
function budget(g,h,k){let t=Math.max(2,Math.floor(32*Math.sqrt(g*h)/k));while(B(k)*B(k)*B(t)*B(t)<1024n*B(g)*B(h))t++;while(t>2&&B(k)*B(k)*B(t-1)*B(t-1)>=1024n*B(g)*B(h))t--;return t;}
// Exact lower bound on two distinct hits in the split draws.
for(let g=2;g<=60;g++)for(let h=1;2*h<=g;h++)for(let k=2;k<=Math.min(25,2*g);k++)for(const s of new Set([k,Math.max(k,g),2*g])){
 const t=budget(g,h,k),a=Math.floor(t/2),b=t-a;
 const den=pow(s,t),num=(pow(s,a)-pow(s-k,a))*(pow(s,b)-pow(s-k+1,b));
 assert(num*B(g)>=den*B(h));
 const q=B(k*t),r=B(4*s);
 assert(num*(q+r)**2n>=den*q*q);
 assert(q*q*B(g)>=(q+r)**2n*B(h));
 counters.rationalBounds++;
}
// Exhaustively enumerate all draws for small rows, independently of the formula.
for(let s=2;s<=6;s++)for(let k=2;k<=s;k++)for(let t=2;t<=5;t++){
 let good=0,split=0;const a=Math.floor(t/2);
 for(let mask=0;mask<s**t;mask++){
  let v=mask;const x=[];for(let j=0;j<t;j++){x.push(v%s);v=Math.floor(v/s);}
  const hit=new Set(x.filter(z=>z<k));if(hit.size>=2)good++;
  const first=x.slice(0,a).find(z=>z<k);
  if(first!==undefined&&x.slice(a).some(z=>z<k&&z!==first))split++;
  counters.drawSequences++;
 }
 const b=t-a,den=pow(s,t),num=(pow(s,a)-pow(s-k,a))*(pow(s,b)-pow(s-k+1,b));
 assert.equal(B(split),num);assert(B(good)>=num&&B(good)<=den);counters.drawExpectation++;
}
// Exact conditional-expectation construction for the entire draw sequence.
function certificate(rows,h){const sites=[...new Set(rows.flat())],s=sites.length,g=rows.length,k=rows[0].length,t=budget(g,h,k);assert(s<=2*g&&2*h<=g);assert(rows.every(r=>r.length===k&&new Set(r).size===k));
 const sets=rows.map(r=>new Set(r));let seen=new Set();
 function numerator(A,r){let out=B(g)*pow(s,r);for(const row of sets){let v=0;for(const z of A){if(row.has(z)&&++v>=2)break;}if(v===1)out-=pow(s-k+1,r);else if(v===0)out-=B(k)*pow(s-k+1,r)-B(k-1)*pow(s-k,r);}return out;}
 assert(numerator(seen,t)>=B(h)*pow(s,t));
 // When t>=s, taking the entire union is already a valid certificate.
 if(t>=s)seen=new Set(sites);else{
  for(let r=t;r>0;r--){const parent=numerator(seen,r);let best=-1n,chosen=null,total=0n;
   for(const z of sites){const A=new Set(seen);A.add(z);const v=numerator(A,r-1);total+=v;if(v>best){best=v;chosen=z;}}
   assert.equal(total,parent);assert(best*B(s)>=parent);seen.add(chosen);counters.drawExpectation++;
  }
 }
 const covered=rows.filter(r=>r.filter(z=>seen.has(z)).length>=2).length;assert(seen.size<=t&&covered>=h);
 counters.certificateFamilies++;if(seen.size<s)counters.strictlyCompressed++;
}
// Synthetic affine line systems with exact pairwise intersection at most one.
for(const p of [3,5,7,11,13]){
 const rows=[];for(let a=0;a<p;a++)for(let b=0;b<p;b++)rows.push(Array.from({length:p},(_,x)=>x*p+(a*x+b)%p));for(let x=0;x<p;x++)rows.push(Array.from({length:p},(_,y)=>x*p+y));
 const g=rows.length,k=p,g0=k*(k-1)+2,E=Math.floor(g0/4);assert(g>=g0&&p*p<g);
 for(const e of [0,Math.floor(E/2),E]){const kept=rows.slice(e);assert(kept.length>=3*g/4);assert(new Set(kept.flat()).size<2*kept.length);for(const H of [1,2,Math.floor(kept.length/2)]){const h=Math.min(H,Math.floor(kept.length/2));assert(h>=Math.min(H,Math.floor(g0/4)));const t=budget(kept.length,h,k);assert(t<=Math.max(2,h<H?Math.ceil(56*h/k):budget(g,H,k)));counters.corruptionChecks++;if(p<=7||H===1)certificate(kept,h);}}
}
const primes=(P)=>Array.from({length:P},(_,i)=>P+1+i).filter(p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;});
function capacity(T,P){const ps=primes(P),pairs=new Set(),cs=[];for(const p of ps){const m=new Map();for(const x of T){const z=((x%p)+p)%p;if(!m.has(z))m.set(z,[]);m.get(z).push(x);}let c=0;for(const v of m.values())if(v.length>=2){const key=v[0]+','+v[1];assert(!pairs.has(key));pairs.add(key);c++;}cs.push(c);}const total=cs.reduce((a,b)=>a+b,0);assert(total<=choose2(T.length));counters.pairCapacityChecks++;
 let es=[1n,...ps.map(()=>0n)];for(const c of cs)for(let h=ps.length;h>0;h--)es[h]+=B(c)*es[h-1];let fac=1n;for(let h=1;h<=ps.length;h++){fac*=B(h);assert(fac*es[h]<=pow(total,h));counters.symmetricSumChecks++;}
}
for(const P of [5,7,11,17,31]){const W=Math.min(14,P*P);for(let m=0;m<(1<<W);m++){const T=[];for(let i=0;i<W;i++)if(m&(1<<i))T.push(i);capacity(T,P);}for(let j=0;j<150;j++){const T=new Set();while(T.size<Math.min(P*P,2+rng(20)))T.add(rng(P*P));capacity([...T].sort((a,b)=>a-b),P);}}
function subsets(N,h){const out=[];function f(a,j){if(a.length===h){out.push(a);return;}for(let x=j;x<N;x++)f([...a,x],x+1);}f([],0);return out;}
// Independent finite enumeration of interpolation outputs and residue cylinders.
for(const [P,Q] of [[7,17],[11,23],[17,37]]){const ps=primes(P);for(let H=1;H<=Math.min(3,ps.length);H++){
 const sub=Array.from({length:H},(_,i)=>subsets(ps.length,i+1)).flat();const field=sub.map(()=>new Map()),res=sub.map(()=>new Map());
 for(let seed=0;seed<Q**H;seed++){let z=seed,coef=[];for(let j=0;j<H;j++){coef.push(z%Q);z=Math.floor(z/Q);}const vals=ps.map(p=>coef.reduceRight((a,c)=>(a*p+c)%Q,0));const rr=vals.map((v,i)=>v%ps[i]);
  for(let j=0;j<sub.length;j++){const a=sub[j].map(i=>vals[i]).join(','),b=sub[j].map(i=>rr[i]).join(',');field[j].set(a,(field[j].get(a)||0)+1);res[j].set(b,(res[j].get(b)||0)+1);}
  // Construct CRT offset by incremental search, using exact BigInt.
  let offset=0n,mod=1n;for(let i=0;i<ps.length;i++){const p=B(ps[i]);while(offset%p!==B(rr[i]))offset+=mod;mod*=p;}for(let i=0;i<ps.length;i++){assert.equal(offset%B(ps[i]),B(rr[i]));counters.crtChecks++;}counters.fieldSeeds++;
 }
 for(let j=0;j<sub.length;j++){const h=sub[j].length;assert.equal(field[j].size,Q**h);for(const v of field[j].values()){assert.equal(v,Q**(H-h));counters.fieldCylinderChecks++;}for(const v of res[j].values()){assert(B(v)*pow(P,h)<=pow(2,h)*pow(Q,H));counters.residueCylinderChecks++;}}
}}
console.log(JSON.stringify(counters));
