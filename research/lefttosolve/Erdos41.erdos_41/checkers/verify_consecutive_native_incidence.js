"use strict";
function assertResult(ok, message){if(!ok) throw new Error(message);}
function finiteRows(p){
  const n=p**3, left=Array.from({length:n},()=>[]), right=Array.from({length:n},()=>[]);
  const index=(x,y,z)=>(x*p+y)*p+z;
  const mod=a=>((a%p)+p)%p;
  for(let x=0;x<p;x++) for(let y=0;y<p;y++) for(let z=0;z<p;z++) for(let u=0;u<p;u++){
    const a=index(x,y,z), b=index(u,mod(u*x-y),mod(u*x*x-z));
    left[a].push(b);right[b].push(a);
  }
  let paths=0;
  for(let a=0;a<n;a++){
    const hits=new Uint8Array(n);
    for(const b of left[a]) for(const a1 of right[b]) if(a1!==a)
      for(const b1 of left[a1]) if(b1!==b){
        assertResult(!hits[b1],"two three-paths with same endpoints");
        assertResult(!left[a].includes(b1),"four-cycle");
        hits[b1]=1;paths++;
      }
  }
  return {left,n,edges:n*p,paths};
}
function gcd(a,b){return b?gcd(b,a%b):a}
function witness(P,Q){
  const {left,n,edges}=finiteRows(2), B=BigInt(16*(P+Q)), p=BigInt(P),q=BigInt(Q);
  const U=Array.from({length:n},(_,i)=>B**BigInt(i));
  const V=Array.from({length:n},(_,i)=>B**BigInt(n+i));
  const F=[...U,...V].map(x=>q*x), A=F.slice();
  for(let i=0;i<n;i++)for(const j of left[i])A.push((p+q)*V[j]-p*U[i]);
  const sums=new Set(), D=new Set();
  for(let k=0;k<A.length;k++){
    for(let h=0;h<k;h++)D.add(A[h]<A[k]?A[k]-A[h]:A[h]-A[k]);
    for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
      let v=A[k]+A[j]+A[i]; assertResult(!sums.has(v),"triple collision");sums.add(v);
    }
  }
  let C=0;
  for(let j=0;j<F.length;j++)for(let i=0;i<j;i++){
    const d=F[j]-F[i];
    if(D.has(p*d/q)&&D.has((p+q)*d/q))C++;
  }
  assertResult(C>=edges,"insufficient genuine native comparisons");
  return {P,Q,old:F.length,ambient:A.length,forced:edges,actual:C,triples:sums.size};
}
function main(){
  const fields=[2,3,5,7,11].map(p=>{const {n,edges,paths}=finiteRows(p);return {p,nPerPart:n,edges,paths};});
  const examples=[];
  for(let q=1;q<=6;q++)for(let p=1;p<=6;p++)
    if(p+q>=4&&gcd(p,q)===1)examples.push(witness(p,q));
  return {fields,examples};
}
const result=main();
if(typeof console!=="undefined")console.log(JSON.stringify(result,null,2));
