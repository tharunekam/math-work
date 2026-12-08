const main = function main(){
 const out={scope:"Exact finite JS arithmetic audit; not Lean or stock acceptance",exhaustiveModuli:0,exhaustiveSupports:0,actualDirectionChecks:0,centralGapChecks:0,fullRowSupports:0,nonprimePowerSubgroups:0,properOrderChecks:0,stratumChecks:0,forbiddenLiftChecks:0,unionChecks:0,weightedChecks:0,highTotientHallChecks:0,oddLowerWitnesses:0,evenLowerWitnesses:0,constructedSupports:0,randomSupports:0,lowTotientSupports:0,failures:0};
 function req(x,s){if(!x)throw Error(s)}
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 function mod(a,m){return (a%m+m)%m}
 function divisors(n){return Array.from({length:n},(_,i)=>i+1).filter(i=>n%i===0)}
 function units(n){return Array.from({length:n-1},(_,i)=>i+1).filter(i=>gcd(i,n)===1)}
 function primePower(t){return divisors(t).filter(x=>x>1&&divisors(x).length===2).length===1}
 function ctx(M){
  const ts=divisors(M).filter(t=>t>1), us=units(M), phi=us.length;
  const js=new Map(), phis=new Map();
  for(const t of ts){let u=units(t),j=Math.max(...u.filter(x=>2*x<=t));let f=t%2?(t-1)/2:t===2?1:t%4===0?t/2-1:t/2-2;req(j===f,`central formula ${M}/${t}`);js.set(t,j);phis.set(t,u.length);out.centralGapChecks++;}
  let c=Math.min(...ts.map(t=>M/t*js.get(t))),p=ts[0],formula=M%2?(p-1)*M/(2*p):M===2?1:M%6===0?M/6:M%4===0?M/4:M*(ts.find(x=>x%2)-2)/(2*ts.find(x=>x%2));
  req(c===formula&&2*c<=M,"cutoff formula");const inv=new Map(us.map(d=>[d,us.find(x=>d*x%M===1)]));
  return {M,ts,us,phi,js,phis,c,k:M-c,inv,primePowers:new Map(ts.map(t=>[t,primePower(t)]))};
 }
 function eligible(C,B,d,k){
  const {M,inv}=C,g=gcd(M,d),t=M/g;
  if(k>=t)return new Set(B.map(x=>x%g)).size<g;
  // In this checker only full order can be truncated at the upper cutoff.
  if(g!==1){const bad=new Set(B);for(let a=0;a<M;a++){let ok=true;for(let i=0;i<k;i++)if(bad.has((a+i*d)%M)){ok=false;break}if(ok)return true}return false;}
  if(!B.length)return true;
  let z=B.map(x=>x*inv.get(d)%M).sort((a,b)=>a-b),gap=z[0]+M-z[z.length-1];
  for(let i=1;i<z.length;i++)gap=Math.max(gap,z[i]-z[i-1]);
  return gap>=k+1;
 }
 function audit(C,B,actual){
  const {M,ts,us,phi,js,phis,k,primePowers}=C,h=B.length;
  let E=0,full=0,proper=0,excluded=new Set();
  for(let d=1;d<M;d++){
   let e=eligible(C,B,d,k);out.actualDirectionChecks++;
   if(actual)req(e===actual(d),`direct row mismatch ${M}/${d}/${B}`);
   if(gcd(d,M)===1){if(e)full++;else{E++;excluded.add(d)}}else if(!e)proper++;
  }
  let cb=0;
  for(let t of ts)if(t<M){let g=M/t;if(new Set(B.map(x=>x%g)).size===g)cb+=phis.get(t);out.properOrderChecks++}
  req(cb===proper,"proper count");
  let count=M-1-E-cb;
  if(phi*2>=M-1){req(count<=M-h,`Hall high totient ${M}/${B}`);out.highTotientHallChecks++}
  else out.lowTotientSupports++;
  if(!full){req(count<=M-h,"saturated-only Hall");return}
  if(h<2)return;
  out.fullRowSupports++;
  let g0=M;for(let b of B)g0=gcd(g0,Math.abs(b-B[0]));let T=M/g0;
  if(!primePowers.get(T))out.nonprimePowerSubgroups++;
  let strata=new Map(),diffs=new Set();
  for(let a of B)for(let b of B){let x=mod(a-b,M);if(x)diffs.add(x)}
  req(diffs.size>=2*(h-1),"difference cardinality");
  for(let x of diffs){let g=gcd(M,x),t=M/g;req(T%t===0,"order divides T");if(!strata.has(t))strata.set(t,new Set());strata.get(t).add(x/g);}
  let liftUnion=new Set();
  for(let [t,V] of strata){
   const j=js.get(t),p=phis.get(t),g=M/t;
   req(g*j>=M-k,"central gap");let lifts=0;
   for(let d of us)if(V.has(j*d%t)){req(excluded.has(d),"forbidden lift");lifts++;liftUnion.add(d);out.forbiddenLiftChecks++}
   req(lifts*p===phi*V.size&&E>=lifts,"fibre count");out.stratumChecks++;
  }
  req(E>=liftUnion.size,"union lower bound");out.unionChecks++;
  req(E*(T-1)>=phi*diffs.size&&phi*diffs.size>=2*phi*(h-1),"weighted exclusion");
  if(count>M-h)req(T>2*phi+1,"deficient subgroup necessary condition");
  out.weightedChecks++;
 }
 for(let M=2;M<=16;M++){
  const C=ctx(M),all=(1<<M)-1;
  let masks=Array.from({length:M},(_,d)=>Array.from({length:M},(_,a)=>{let s=0;for(let i=0;i<C.k;i++)s|=1<<((a+i*d)%M);return s}));
  out.exhaustiveModuli++;
  for(let z=0;z<=all;z++){let B=[];for(let i=0;i<M;i++)if(z>>i&1)B.push(i);audit(C,B,d=>masks[d].some(s=>(s&z)===0));out.exhaustiveSupports++}
 }
 let seed=0x711d1;
 function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 for(let M of [21,25,27,30,35,36,45,48,55,60,63,75,77,81,84,99,105,120,135,143,165,189,210,225,231,255,273,315,385]){
  const C=ctx(M);
  for(let i=0;i<24;i++){
   let d=C.us[rand(C.us.length)],a=rand(M),h=2+rand(Math.max(1,C.c-1));let idx=new Set([0]);while(idx.size<Math.min(h,C.c))idx.add(rand(C.c));
   audit(C,[...idx].map(j=>(a+j*d)%M));out.constructedSupports++;
   let B=new Set(),r=rand(M+1);while(B.size<r)B.add(rand(M));audit(C,[...B]);out.randomSupports++;
  }
 }
 for(let M=3;M<=401;M+=2){let C=ctx(M),p=C.ts[0],g=M/p,k=(M+g)/2-1;for(let d=1;d<M;d++){req(eligible(C,[0,g],d,k),`odd witness ${M}/${d}`);out.actualDirectionChecks++}out.oddLowerWitnesses++}
 for(let M=8;M<=240;M+=4){if(M%12===0||M%8===0&&M%3!==0){let C=ctx(M),g=M%12===0?M/6:M/4;for(let d=1;d<M;d++){req(eligible(C,[0,g],d,M-g-1),`even witness ${M}/${d}`);out.actualDirectionChecks++}out.evenLowerWitnesses++}}
 return out;
};
console.log(JSON.stringify(main(),null,2));
