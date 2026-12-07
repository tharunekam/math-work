"use strict";
const assert=require("node:assert/strict");
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function rat(n,d=1n){const g=gcd(n<0n?-n:n,d);return [n/g,d/g];}
function add(a,b){return rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);}
function sub(a,b){return add(a,[-b[0],b[1]]);}
function div(a,b){return rat(a[0]*b[1],a[1]*b[0]);}
function eq(a,b){return a[0]*b[1]===a[1]*b[0];}
function frac(x){return x.map(String).join("/");}
const zero=rat(0n),one=rat(1n),a=rat(7n,10n);
const levels=[a,rat(3n,4n),rat(4n,5n),rat(9n,10n),one];
const rows=levels.map((t,i)=>{
  const v=Array(levels.length*2).fill(zero);
  for(let j=0;j<i;j++)v[j]=sub(div(a,levels[j]),div(a,levels[j+1]));
  v[levels.length+i]=div(a,t);
  assert(eq(v.reduce(add,zero),one));return v;
});
const pairwise=[];
for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){
  let overlap=zero;
  for(let k=0;k<rows[i].length;k++){
    const p=rows[i][k],q=rows[j][k];overlap=add(overlap,p[0]*q[1]<=q[0]*p[1]?p:q);
  }
  const tv=sub(one,overlap);assert(eq(tv,div(a,levels[i])));
  pairwise.push([frac(levels[i]),frac(levels[j]),frac(tv)]);
}
// Prefix and tail likelihoods of actual finite Euler masks. All shell comparisons use rational ratios.
function masks(ps){
  const out=[];
  for(let u=0;u<(1<<ps.length);u++){
    let n=1n,d=1n,w=1n;
    for(let i=0;i<ps.length;i++){
      const p=BigInt(ps[i]);if((u>>i)&1){n*=p-1n;d*=p;}else w*=p-1n;
    }
    out.push({n,d,w});}
  return out;
}
const small=[2,3,5,7,11,13,17],large=[19,23,29,31,37,41,43];
const m=masks(small),r=masks(large),all=masks([...small,...large]);
const exact=[];
for(const [A,B,N] of [[3,4,20],[3,4,50],[5,8,60],[7,10,100]]){
  const b=BigInt(B),a0=BigInt(A),h=BigInt(N);
  const hit=(n,d)=>{const z=(b*n-a0*d)*h;return z>=d*b&&z<=2n*d*b;};
  const direct=all.reduce((z,k)=>z+(hit(k.n,k.d)?k.w:0n),0n);
  const two=m.reduce((z,k)=>z+k.w*r.reduce((w,v)=>w+(hit(k.n*v.n,k.d*v.d)?v.w:0n),0n),0n);
  assert(direct===two&&direct>0n);exact.push({A,B,N,numerator:String(direct)});
}
console.log(JSON.stringify({limitingPairwiseTV:pairwise,exactFiniteShells:exact,completeMasks:all.length},null,2));
