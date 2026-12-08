'use strict';
const {split}=require('./torsion-first.js');
const {primeAlgebra}=require('./prime-polynomial.js');
const {records,population}=require('./residue-scan.js');
const gcd=(a,b)=>b?gcd(b,a%b):a,units=n=>Array.from({length:n},(_,i)=>i).filter(i=>gcd(i,n)===1),mod=(x,N)=>(x%N+N)%N;
function pairs(first,second){const rows=[];
 for(const m of first)for(const n of second){const N=m*n/gcd(m,n),G=units(N),seen=new Set();for(const ai of units(m))for(const bi of units(n)){const a=ai*N/m,b=bi*N/n,key=a*N+b;if(seen.has(key))continue;
  const orbit=new Set(G.map(k=>mod(a*k,N)*N+mod(b*k,N)));for(const x of orbit)seen.add(x);rows.push({m,n,N,a,b,orbitsize:orbit.size});}}
 return rows;}
function modular(model,table,first,second,begin,end){
 const out=[],B=records(model),fs=table.factors.map(z=>({ids:z.ids,poly:z.poly.map(([a,b,c])=>[a,b,Number(c)])})),F=new Map();
 for(const r of pairs(first,second).slice(begin,end)){const {N,a,b}=r,positions=B.pins.map(([i,j])=>mod(i*a+j*b,N)),ch=[];
  for(let i=0;i<5;i++)for(let j=0;j<i;j++){const h=mod(positions[i]-positions[j],N);ch.push(Math.min(h,N-h));}
  if(new Set(positions).size<5||new Set(ch).size!==6){out.push({...r,invalid:true});continue;}
  const trials=[];for(const at of [16001,42001]){const key=N+','+at;if(!F.has(key)){const z=split(N,at),K=primeAlgebra(z.p);F.set(key,[z,K]);}const [{p,u:g},K]=F.get(key);
   const U=K.pow(g,a),V=K.pow(g,b),up=[1],vp=[1],ids=new Set();
   for(const z of fs){let w=0;for(const [i,j,c] of z.poly){while(up.length<=i)up.push(up.at(-1)*U%p);while(vp.length<=j)vp.push(vp.at(-1)*V%p);w=K.red(w+(up[i]*vp[j]%p)*c);}if(!w)for(const id of z.ids)ids.add(id);}
   const cut=model===0?10:6;if(ids.size<cut){trials.push({p,g,records:ids.size,upper:5+([2,6][model])+ids.size});break;}
   const xx=population(K,model,U,[K.red(-V),1],ids,B);trials.push({p,g,records:ids.size,upper:xx.upper,...(xx.upper>=17?{ids:[...ids].sort((x,y)=>x-y)}:{})});if(xx.upper<17)break;
  }out.push({...r,trials});}
 return out;
}
module.exports={pairs,modular};
