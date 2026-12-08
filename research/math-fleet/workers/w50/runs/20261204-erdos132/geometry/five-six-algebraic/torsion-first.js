'use strict';
const {primeAlgebra}=require('./prime-polynomial.js');
const {records,scan}=require('./residue-scan.js');
function orders(D){const n=2*D*D,phi=Array.from({length:n+1},(_,i)=>i);for(let p=2;p<=n;p++)if(phi[p]===p)for(let j=p;j<=n;j+=p)phi[j]-=phi[j]/p;return Array.from({length:n-2},(_,i)=>i+3).filter(i=>i>=4&&phi[i]<=D);}
function split(N,at){const divisors=[];for(let p=2;p<=N;p++)if(N%p===0&&!divisors.some(d=>p%d===0))divisors.push(p);
 for(let k=Math.ceil((at-1)/N);;k++){const p=k*N+1;if(p%2===0)continue;let good=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){good=false;break;}if(!good)continue;
  const K=primeAlgebra(p);for(let t=2;t<p;t++){const u=K.pow(t,k);if(divisors.every(d=>K.pow(u,N/d)!==1))return {p,u};}}}
function check(model,factors,start,end){const D=[200,144][model],o=orders(D),B=records(model),out=[];
 for(const n of o.slice(start,end)){let trials=[];for(const base of [16001,42001]){const {p,u}=split(n,base);const r=scan(model,factors,p,u,B);trials.push({p,...r});if(!r.possible)break;}out.push({order:n,trials});}
 return out;}
module.exports={orders,split,check};
if(require.main===module){const [m,a,b,out]=process.argv.slice(2);require('fs').writeFileSync(out,JSON.stringify(check(Number(m),require('./factors-'+m+'.json'),Number(a),Number(b)))+'\n');}
