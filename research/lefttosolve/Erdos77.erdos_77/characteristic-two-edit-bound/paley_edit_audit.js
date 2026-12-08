'use strict';

function check(ok,m){if(!ok)throw Error(m);}
function pop(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function prime(p){return {q:p,add:(a,b)=>(a+b)%p,neg:a=>(p-a)%p,mul:(a,b)=>(a*b)%p};}
function quadratic(F,d){
  const n=F.q,lo=a=>a%n,hi=a=>Math.floor(a/n),enc=(a,b)=>a+n*b;
  return {q:n*n,add:(a,b)=>enc(F.add(lo(a),lo(b)),F.add(hi(a),hi(b))),neg:a=>enc(F.neg(lo(a)),F.neg(hi(a))),
    mul:(a,b)=>enc(F.add(F.mul(lo(a),lo(b)),F.mul(d,F.mul(hi(a),hi(b)))),F.add(F.mul(lo(a),hi(b)),F.mul(hi(a),lo(b))))};
}
function phi(q,b){return q*b*(q-b)/2;}
function graph(F){
  const squares=new Set(Array.from({length:F.q-1},(_,i)=>F.mul(i+1,i+1)));
  const n=F.q,C=Array.from({length:n},(_,i)=>Int8Array.from({length:n},(_,j)=>i===j?0:squares.has(F.add(j,F.neg(i)))?1:-1));
  for(let i=0;i<n;i++){
    check(C[i].reduce((s,v)=>s+v,0)===0,'zero row sum');
    for(let j=0;j<n;j++){
      let z=0;for(let k=0;k<n;k++)z+=C[i][k]*C[j][k];
      check(z===(i===j?n-1:-1)&&C[i][j]===C[j][i],'signed Gram');
    }
  }
  return {C,squares};
}
function exhaustive(F,C,squares,q){
  const n=F.q,neighbors=C.map(r=>r.reduce((w,v,j)=>v===1?w|(1<<j):w,0));
  const max=Array(n+1).fill(-Infinity),number=Array(n+1).fill(0),winners=[];
  const target=q?phi(q,(q-1)/2):8;let g=0,u=0,w=0,clique=0,indep=0;
  for(let z=0;z<2**n;z++){
    if(z){
      const bit=z&-z,i=31-Math.clz32(bit);
      if(w&bit){w^=bit;u--;g-=2*pop(w&neighbors[i])-u;}
      else {g+=2*pop(w&neighbors[i])-u;u++;w^=bit;}
    }
    const pairs=u*(u-1)/2;if(g===pairs)clique=Math.max(clique,u);if(g===-pairs)indep=Math.max(indep,u);
    if(q){
      const b=Math.floor(u/q),t=u%q;
      check(g<=phi(q,b)-b*t+t*(t-1)/2,'affine edge profile');
      const upper=4*q*phi(q,b)+4*t*(phi(q,b+1)-phi(q,b))-(t%2?(q-t)**2:t*t);
      check(4*q*g<=upper,'integral spectral bound');
    }
    if(g>max[u]){max[u]=g;number[u]=1;}else if(g===max[u])number[u]++;
    if(g===target)winners.push(w);
  }
  check(Math.max(...max)===target,'global rank-one optimum');
  if(q)for(let s=0;s<=n;s++){
    const b=Math.floor(s/q),t=s%q;
    check(max[s]===phi(q,b)-b*t+t*(t-1)/2,'all sizes attained');
  }
  const unseen=new Set(winners),orbits=[];
  while(unseen.size){
    const w=Math.min(...unseen),orbit=new Set();
    for(const a of squares)for(let b=0;b<n;b++)for(let fr=0;fr<=(q?1:0);fr++){
      let z=0;for(let i=0;i<n;i++)if((w>>>i)&1){let y=i;if(fr){y=1;for(let e=0;e<q;e++)y=F.mul(y,i);}z|=1<<F.add(F.mul(a,y),b);}
      orbit.add(z);
    }
    for(const z of orbit)check(unseen.delete(z),'symmetry orbit');
    orbits.push({mask:w,size:pop(w),orbit_size:orbit.size});
  }
  return {subsets:2**n,clique,independence:indep,gain:target,error:n*(n-1)/4-target,optimal_masks:winners.length,orbits,max_gain_by_size:max};
}
function square(q){
  const F=q===9?quadratic(prime(3),2):prime(q);
  const sq=new Set(Array.from({length:q-1},(_,i)=>F.mul(i+1,i+1)));
  const d=Array.from({length:q-1},(_,i)=>i+1).find(x=>!sq.has(x));
  const Q=quadratic(F,d),n=q*q,{C,squares}=graph(Q);let gain=0;
  for(let s=0;s<=n;s++){
    if(s)for(let j=0;j<s-1;j++)gain+=C[s-1][j];
    const b=Math.floor(s/q),t=s%q;check(gain===phi(q,b)-b*t+t*(t-1)/2,'all prefix sizes');
  }
  for(let r=2;r<=q+2;r++){
    const b=Math.floor(q/r),c=q%r;let g=0;
    for(let j=0;j<r;j++)g+=phi(q,b+(j<c?1:0));
    check(2*g===q*(n-c*(b+1)**2-(r-c)*b*b),'balanced cluster optimum');
  }
  const out={q,vertices:n,gram_entries:n*n,nested_masks:n+1,rank_one_errors:(n-1)*(2*n-q)/8};
  if(q<=5)out.all_subsets=exhaustive(Q,C,squares,q);
  return out;
}
const F=prime(17),P=graph(F);
console.log(JSON.stringify({paley17:exhaustive(F,P.C,P.squares,0),square_paley:[3,5,7,9,11,13,17].map(square)},null,2));
