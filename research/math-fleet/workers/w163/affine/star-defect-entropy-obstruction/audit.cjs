"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const add=(a,b)=>a.map((x,i)=>x^b[i]);
const mul=(a,b)=>a.map(x=>{let z=0;for(let i=0;i<b.length;i++)if((x>>i)&1)z^=b[i];return z});
const zero=a=>a.every(x=>!x);
const br=(a,b)=>add(mul(a,b),mul(b,a));
const parity=x=>{let s=0;while(x){s^=1;x&=x-1}return s};
const star=(n,x)=>[x<<1,...Array.from({length:n},(_,i)=>(x>>i)&1)];
const defect=t=>add(mul(t,t),t);
const pack=a=>a.reduce((z,x,i)=>z|(BigInt(x)<<BigInt(i*a.length)),0n);
function rank(a){const piv=new Map();for(let z of a){z=BigInt(z);while(z){let k=z.toString(2).length-1;if(piv.has(k))z^=piv.get(k);else{piv.set(k,z);break}}}return piv.size}
let seed=91321;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>8};
const count={rankChecks:0,commutators:0,centralPairs:0,affineSlices:0,variationDimensions:0,polarDimensions:0,compressionChecks:0};
for(let n=1;n<=7;n++){
 const N=1<<n,T=Array.from({length:N},(_,x)=>star(n,x)),F=T.map(defect);
 let sum=0;
 for(let x=0;x<N;x++){
  const r=rank(F[x]);sum+=2*r;
  assert(r===(x===0?0:parity(x)?1:2),"rank formula");count.rankChecks++;
  assert(T[x].slice(1).every(z=>(z>>1)===0),"hub compression");count.compressionChecks++;
  for(let y=0;y<N;y++){
   const c=br(F[x],T[y]);let expected=x===0||y===0||x===y;
   assert(zero(c)===expected,"central pair");
   if(expected)count.centralPairs++;count.commutators++;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const e=(((x>>i)&1)&((y>>j)&1))^(((y>>i)&1)&((x>>j)&1));
    assert(((c[i+1]>>(j+1))&1)===e,"cross block");
   }
  }
 }
 assert(sum===3*N-4,"mean defect rank");
 for(let trial=0;trial<180;trial++){
  const m=trial%(n+1),basis=[];
  while(basis.length<m){const x=rand()%N;if(rank([...basis,x])>basis.length)basis.push(x)}
  let H=[0];for(const b of basis)H=H.concat(H.map(x=>x^b));
  const a=rand()%N,S=H.map(x=>x^a);
  const c=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)c.push(pack(br(T[basis[i]],T[basis[j]])));
  assert(rank(c)===m*(m-1)/2,"polar dimension");count.polarDimensions++;
  assert(rank(S.map(x=>pack(add(F[x],F[a]))))===m*(m+1)/2,"variation dimension");count.variationDimensions++;
  const central=S.every(x=>S.every(y=>zero(br(F[x],T[y]))));
  assert(central===(m===0||(m===1&&H.includes(a))),"central slice classification");count.affineSlices++;
 }
}
console.log(JSON.stringify(count));
