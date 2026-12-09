/* Filter any generic real component of a two-parameter saturated Gram flat.
   One fixed noncollinear anchor triple is used for all observers. Its three
   old labels uniquely determine its position and remain distinct in reduction. */
'use strict';
const {primes}=require('./five-height-residue.js');
function pow(a,k,p){let v=1;while(k){if(k%2)v=v*a%p;a=a*a%p;k=Math.floor(k/2);}return v;}
function run(row,f){
 const piv=row.B.map(r=>r.findIndex(e=>e)),free=[0,1,2,3,4].filter(i=>!piv.includes(i));
 function test(p,a,b){
  const mod=x=>(x%p+p)%p,inv=z=>pow(mod(z),p-2,p),q=[0,0,0,0,0];q[free[0]]=a;q[free[1]]=b;
  row.B.forEach((r,j)=>{q[piv[j]]=mod(-r[5]-r[free[0]]*a-r[free[1]]*b)*inv(r[piv[j]])%p;});
  const [t,c,X,Y,H]=q,D=mod(H-X*X);if(!D)return null;
  const raw=[1,4,t,mod(4*t)];for(const s of [-1,0,1])for(const v of [-1,0,1])raw.push(mod(H+s*s+t*v*v-2*s*X+2*v*Y-2*s*v*c));
  const L=[...new Set(raw)];if(L.length!==8||L.includes(0))return null;const S=new Set(L),di=inv(D);let count=0;
  for(const r of L)for(const u of L)for(const x of L){
   const A=mod(1+r-u),B=mod(H+r-x);
   if(mod(H*(A*A%p)-mod(2*X*A)*B+B*B-4*D*r))continue;
   if(!S.has(mod(2+2*r-u)))continue;
   const V=mod(c*mod(H*A-X*B)+Y*mod(B-X*A))*di%p;
   if(S.has(mod(x+t+2*Y-V))&&S.has(mod(x+t-2*Y+V)))count++;
  }
  return {id:row.id,f,p,a,b,q,cap:count};
 }
 for(const p of primes.slice(0,30)){
  function runAt(a,b){if(f.reduce((z,[i,j,v])=>(z+(v*pow(a,i,p)%p)*pow(b,j,p))%p,0))return null;
   const r=test(p,a,b);return r&&r.cap<11?r:null;}
  for(let k=0;k<30;k++){const a=(k*251+17)%p;
   for(let b=0;b<p;b++){const out=runAt(a,b);if(out)return out;}
   for(let b=0;b<p;b++){const out=runAt(b,a);if(out)return out;}
  }
 }throw Error('unresolved component '+row.id+' '+JSON.stringify(f));
}
module.exports={run};if(require.main===module)for(const row of require('./eight-rank-three-components.json'))for(const f of row.components)console.log(JSON.stringify(run(row,f)));
