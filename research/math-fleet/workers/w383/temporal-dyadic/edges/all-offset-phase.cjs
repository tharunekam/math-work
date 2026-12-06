'use strict';
function audit(k,maxQ,deepQ=4){
 const N=2**k,L=(maxQ+1)*N,P=[1n],row=[1n];
 for(let j=1;j<=L;j++){let a=P[j-1],b=row[j-1];P.push(a^(a<<1n)^(a<<2n));row.push((b<<2n)^((b<<1n)|b));}
 const bit=(x,j)=>j>=0&&!!((x>>BigInt(j))&1n), tau=(q)=>{let s=0;while(q){s^=1;q&=q-1}return s};
 let edges=0,centers=0;
 for(let q=0;q<=maxQ;q++)for(let t=0;t<N;t++){
  const M=q*N;let edge=0,inner=0;
  for(let d=0;d<M;d++){let age=t+M-1-d,x=row[age],g=P[d];
   const stops=new Set([0,1,2,2*age-1,2*age-2,2*age-3].filter(r=>0<=r&&r<2*age));
   for(let a of stops)edge^=+(bit(g,d+a-age)&&bit(x,a)&&bit(x,a+1));
   if(q<=deepQ)for(let i=Math.max(3,age-d);i<=Math.min(2*age-4,age+d);i++)inner^=+(bit(g,d+i-age)&&bit(x,i)&&bit(x,i+1));
  }
  const expected=q===0?0:t===0?(1^tau(q)):t===1?(tau(q-1)^(k%2)):tau(q);
  if(edge!==expected)throw Error('disjoint physical boundary mismatch '+[N,q,t,edge,expected]);
  if(q<=deepQ){if(+bit(row[M+t],M+t)!==(+bit(row[t],t)^expected^inner))throw Error('stationary identity');centers++;}
  edges++;
 }
 return {k,N,maxQ,deepQ,edges,centers};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify([2,3,4,5,6].map(k=>audit(k,20)),null,2));
