"use strict";
function directTwoIndexTest(){
 const primes=[59,179,239,419],moves=[-3,-1,1,2,3],rows=[];let checks=0;
 for(const q of primes){
  const mod=v=>(v%q+q)%q,mul=(a,b)=>mod(a*b);
  function pow(v,h){let o=1;for(;h;h=Math.floor(h/2)){if(h%2)o=mul(o,v);v=mul(v,v);}return o;}
  const sr=pow(5,(q+1)/4),alpha=mul(sr+1,(q+1)/2),X=[1],F=[0,1],L=q-1,qr=new Uint8Array(q);
  for(let x=1;x<q;x++)qr[mul(x,x)]=1;
  for(let k=1;k<L;k++){X.push(mul(X[k-1],alpha));F.push(mod(F[k]+F[k-1]));}
  if(F[L]!==0)throw Error("bad period");
  const H=new Set(X.filter((_,i)=>i%2===0)).size;
  for(const a of moves)for(const b of moves){
   const s=pow(alpha,modExp(b)),s2=mul(s,s),inv=pow(s2,q-2),eta=b%2===0?1:-1;
   if(s2===1||s2===q-1)throw Error("degenerate characteristic");
   let counts=[0,0,0,0],deg=[new Set(),new Set(),new Set(),new Set()];
   for(let i=0;i<L;i++){
    const A=mod(F[(i+a+L)%L]-F[i]);
    for(let j=0;j<L;j++){
     const c=(i%2)*2+j%2,e=j%2?-1:1,middle=mod(2*e*(1-eta)+5*A),disc=mod(mul(middle,middle)-4*mul(s2-1,inv-1));
     if(disc===0)deg[c].add(X[i]);
     const y2=mul(X[j],X[j]),y4=mul(y2,y2),v=F[(j+b+L)%L],d=mod(A+mul(v,v)-mul(F[j],F[j]));
     const right=mod(mul(s2-1,y4)+mul(middle,y2)+inv-1);
     if(mul(mul(5,y2),d)!==right)throw Error("two-index Binet identity");
     counts[c]+=qr[d];checks++;
    }
   }
   if(deg.some(s=>s.size>4))throw Error("too many degenerate fibers");
   let count=(L/2)**2;rows.push({q,a,b,parity_pair_denom:count,square_numerators:counts,exceptional_x:deg.map(s=>s.size),subgroup:H});
  }
  function modExp(n){return (n+L)%L;}
 }
 return {primes,moves,original_index_pairs_checked:checks,complete_fiber_tables:rows.length,maximum_bad_x:Math.max(...rows.flatMap(x=>x.exceptional_x)),minimum_square_fraction:Math.min(...rows.flatMap(x=>x.square_numerators.map(n=>n/x.parity_pair_denom))),rows,exit:0};
}
if(typeof module!=="undefined")module.exports={directTwoIndexTest};
