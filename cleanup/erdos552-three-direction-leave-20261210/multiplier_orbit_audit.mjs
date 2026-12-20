// Exact neo-difference-set multiplier audit. Run: node multiplier_orbit_audit.mjs
function main(){
 const assert=(c,m)=>{if(!c)throw Error(m)};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const factors=n=>{const a=[];for(let d=2;d*d<=n;d++)if(n%d===0){a.push(d);while(n%d===0)n/=d}if(n>1)a.push(n);return a};
 const order=(x,p)=>{let a=x%p,r=1;while(a!==1){a=a*x%p;r++;assert(r<p,"order")}return r};
 const counts={fields:0,prior:0,order2OnlyExcluded:0,fullExcluded:0,extraBeyond2:0,survive:0,orderAgreement:0};
 const survivors=[],extra=[],excludedExamples=[];
 for(let p=3;p<=10000;p+=2){
  if(factors(p).length!==1||factors(p)[0]!==p)continue;
  for(let q=p,a=1;q<=10000;q*=p,a++){
   if(q<5)continue;counts.fields++;
   if(q%8!==7)continue;counts.prior++;
   const fs=factors(q+1),r=fs.map(x=>order(x,p)).reduce(lcm,1),r2=order(2,p);
   const M=new Set([1]),queue=[1];for(let i=0;i<queue.length;i++)for(const ell of fs){const v=queue[i]*ell%p;if(!M.has(v)){M.add(v);queue.push(v)}}
   assert(M.size===r&&r%2===1,"multiplier group");counts.orderAgreement++;
   const fail2=r2*(r2-1)>p-1,fail=r*(r-1)>p-1;
   if(fail2)counts.order2OnlyExcluded++;
   if(fail){counts.fullExcluded++;if(excludedExamples.length<12)excludedExamples.push({p,a,q,r,r2});if(!fail2){counts.extraBeyond2++;extra.push({p,a,q,r,r2,fs})}}
   else {counts.survive++;survivors.push({p,a,q,r,r2})}
  }
 }
 const controls=[];let pairs=0,congruences=0;
 for(const [m,poly] of [[2,7],[3,11],[4,19],[5,37],[6,67],[7,131],[8,285],[9,529]]){
  const q=2**m-1,ex=[],log=Array(q+1).fill(-1);let v=1;
  for(let x=0;x<q;x++){assert(log[v]===-1,"primitive");ex.push(v);log[v]=x;v*=2;if(v>q)v^=poly}
  assert(v===1,"period");const D=[],mod=x=>(x%q+q)%q;
  for(let x=1;x<q;x++){const h=log[1^ex[x]];D.push([h,mod(h-x)])}
  const ix=(a,b)=>mod(a)*q+mod(b);
  const S=new Set(D.map(([a,b])=>ix(a,b)));
  assert(S.size===q-1,"size");
  const hist=new Int32Array(q*q),cross=new Int32Array(q*q);
  for(const [a,b] of D)for(const [c,d] of D){hist[ix(a-c,b-d)]++;cross[ix(2*a-c,2*b-d)]++;pairs++}
  for(let a=0;a<q;a++)for(let b=0;b<q;b++){
   const e=(a===0&&b===0)?q-1:(a===0||b===0||a===b)?0:1;
   assert(hist[ix(a,b)]===e,"difference");assert(cross[ix(a,b)]===e,"multiplier histogram");congruences++;
  }
  assert(D.every(([a,b])=>S.has(ix(2*a,2*b))),"multiplier");
  const R=order(2,q);assert(R===m&&R*(R-1)<=q-1,"orbit size");
  for(const [a,b] of D){
   const d=lcm(q/gcd(q,a),q/gcd(q,b)),r=order(2,d);
   assert(r*(r-1)<=d-1,"point order bound");
  }
  controls.push({m,q,points:D.length,order:R,differences:D.length**2});
 }
 return {counts,excludedExamples,extra,survivors,controls,pairs,congruences,allAssertionsPassed:true};
}
console.log(JSON.stringify(main(),null,2));
