// Exhaustive symmetric-set spectral equality check.
const audit=()=>{
 const assert=(b,m)=>{if(!b)throw Error(m||"assertion")};let totals={sets:0,feasibleEquality:0,fullDegreeEquality:0,partialDegreeEquality:0,varianceChecks:0,periodChecks:0};
 for(const p of [3,5]){
  const Q=p*p,s=p,mod=x=>(x%p+p)%p,c=Array.from({length:p-1},(_,i)=>i+1).find(x=>!Array.from({length:p},(_,i)=>mod(i*i)).includes(x));
  const add=(a,b)=>mod(a%p+b%p)+p*mod(Math.floor(a/p)+Math.floor(b/p)),neg=a=>mod(-a%p)+p*mod(-Math.floor(a/p)),mul=(a,b)=>mod((a%p)*(b%p)+c*Math.floor(a/p)*Math.floor(b/p))+p*mod((a%p)*Math.floor(b/p)+(b%p)*Math.floor(a/p));
  let sq=new Set();for(let a=1;a<Q;a++)sq.add(mul(a,a));const chi=a=>a===0?0:sq.has(a)?1:-1;
  const reps=Array.from({length:Q-1},(_,i)=>i+1).filter(a=>a<neg(a));
  for(let mask=0;mask<2**reps.length;mask++)for(let zero=0;zero<=1;zero++){
   const D=new Set(zero?[0]:[]);for(let i=0;i<reps.length;i++)if(mask>>i&1){D.add(reps[i]);D.add(neg(reps[i]))}
   let r=D.size;if(!r)continue;totals.sets++;
   const diff=new Set();let S=0;for(let a of D)for(let b of D){let x=add(a,neg(b));diff.add(x);S+=chi(x)}
   let B=[...diff].filter(x=>sq.has(x)).length;
   assert(S<=2*B*r-r*(r-1),"upper");assert(s*S>=-Q*r+r*r,"spectral lower");
   const k=Q-1-2*B; // necessary cap only, independent of label pairing
   if(k<=0||r*(s+1)!==s*(s+1)+(Q-1-k)*s)continue;
   totals.feasibleEquality++;
   if(k===Q-1){assert(r===s);totals.fullDegreeEquality++;continue;}
   totals.partialDegreeEquality++;let P=new Set();for(let a=0;a<Q;a++)if([...D].every(b=>D.has(add(a,b))))P.add(a);
   for(let a of diff)if(sq.has(a)){assert(P.has(a));totals.periodChecks++}
   const h=P.size;assert(h>=s);assert(h===r&&[...D].every(a=>P.has(a)),"rigidity");
   let vs=0;for(let y=0;y<Q;y++){let T=[...P].reduce((z,a)=>z+chi(add(y,a)),0);vs+=T*T;}assert(vs===h*(Q-h),"variance");totals.varianceChecks++;
   let u=r/s;assert(Number.isInteger(u)&&u>1&&k===(s+1)*(s-u));while(u%p===0)u/=p;assert(u===1,"power");
  }
 }
 return totals;
};
console.log(JSON.stringify(audit(),null,2));
