"use strict";
function regression(){
  let seed=4181; const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  function assert(x){if(!x)throw Error("failed exact regression")}
  function sums(lists){let a=[0];for(const l of lists){const b=[];for(const x of a)for(const y of l)b.push(x+y);a=b}return a.sort((a,b)=>a-b)}
  function coeff(K){let a=[1];for(const k of K){const b=Array(a.length+k-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<k;j++)b[i+j]+=a[i];a=b}return a}
  function cap(K,W){const a=coeff(K),w=Math.min(W+1,a.length),i=Math.floor((a.length-w)/2);return a.slice(i,i+w).reduce((s,x)=>s+x,0)}
  function maxInterval(a,W){let j=0,m=0;for(let i=0;i<a.length;i++){while(a[i]-a[j]>W)j++;m=Math.max(m,i-j+1)}return m}
  let cases=0,intervals=0,tuples=0,nontrivial=0,nativeTriples=0,nativeBlocks=0,rank2=0,rank2Nontrivial=0;
  for(let t=0;t<350;t++){const K=Array.from({length:2+rnd(5)},()=>1+rnd(6)),lists=K.map(k=>{let x=rnd(20)-10;return Array.from({length:k},()=>x+=1+rnd(8))});const a=sums(lists),flat=sums(K.map(k=>Array.from({length:k},(_,j)=>j)));tuples+=a.length;for(let w=0;w<=12;w++){const b=cap(K,w);assert(maxInterval(a,w)<=b);assert(maxInterval(flat,w)===b);intervals++;if(b<a.length)nontrivial++}cases++}
  function donor(p){const B=3*p,A=Array.from({length:p},(_,i)=>i+B*((i*i)%p)+B*B*((i*i*i)%p));const set=new Set();for(let i=0;i<p;i++)for(let j=i;j<p;j++)for(let k=j;k<p;k++){const v=A[i]+A[j]+A[k];assert(!set.has(v));set.add(v);nativeTriples++}return A}
  for(const p of [17,19,23,29,31]){const A=donor(p);
    for(let t=0;t<24;t++){
      const a=A.slice();for(let j=a.length-1;j>0;j--){const k=rnd(j+1);[a[j],a[k]]=[a[k],a[j]]}
      const groups=2+rnd(Math.floor(p/6)-1);const blocks=[];for(let j=0;j<groups;j++){const axes=[];for(let l=0;l<3;l++){const sign=rnd(2)?1:-1;axes.push(a.slice(6*j+2*l,6*j+2*l+2).map(x=>sign*x))}const b=sums(axes);assert(new Set(b).size===8);blocks.push(b);nativeBlocks++}
      const all=sums(blocks);tuples+=all.length;const K=blocks.map(b=>b.length);for(const w of [0,1,3,7,12,25,100,500]){const b=cap(K,w);assert(maxInterval(all,w)<=b);intervals++;if(b<all.length)nontrivial++}
      const U=blocks[0],V=blocks[1];for(let q=0;q<12;q++){const u=U[rnd(U.length)],v=V[rnd(V.length)],wp=rnd(15),wm=rnd(15),P=u+v-rnd(wp+1),M=u-v-rnd(wm+1);let c=0;for(const x of U)for(const y of V)if(P<=x+y&&x+y<=P+wp&&M<=x-y&&x-y<=M+wm)c++;const w=Math.floor((wp+wm)/2),bound=cap([U.length],w)*cap([V.length],w);assert(c<=bound);assert(c>=1);rank2++;if(bound<U.length*V.length)rank2Nontrivial++}
    }
  }
  // Independent exact exhaustive two-form check on compact, nontrivial arbitrary lists.
  for(let t=0;t<300;t++){const U=[0,2,4,7,10],V=[-3,-1,2,3,9],wp=rnd(5),wm=rnd(5),u=U[rnd(5)],v=V[rnd(5)],P=u+v-rnd(wp+1),M=u-v-rnd(wm+1);let c=0;for(const x of U)for(const y of V)if(P<=x+y&&x+y<=P+wp&&M<=x-y&&x-y<=M+wm)c++;const w=Math.floor((wp+wm)/2),bound=cap([5],w)**2;assert(c>=1&&c<=bound);rank2++;if(bound<25)rank2Nontrivial++}
  return {cases,intervals,tuples,nontrivial,nativeTriples,nativeBlocks,rank2,rank2Nontrivial};
}
console.log(JSON.stringify(regression()));
