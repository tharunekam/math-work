'use strict';
const assert=(b,s)=>{if(!b)throw Error(s);};
function primeAfter(n){for(let p=n+1;;++p){let ok=true;for(let i=2;i*i<=p;++i)if(!(p%i)){ok=false;break;}if(ok)return p;}}
function addressSet(count){
  const A=[];
  for(let x=0;A.length<count;++x){
    const S=[...A,x];let ok=true;
    for(const c of S)for(const a of S)for(const b of S)for(const d of S)
      if(4*c===2*a+b+d&&!(a===c&&b===c&&d===c))ok=false;
    if(ok)A.push(x);
  }
  return A;
}
function searchModel(L,num) {
  const A=addressSet(num), W=20*(L+2), M=W*A[A.length-1]+L;
  const p=primeAfter(100*Math.max(M+1,(L+2)**2)), P=BigInt(p),D=100n*P;
  const U=D**4n, Z=2n*U;
  const e=i=>{const x=BigInt(i);return x*D+(x*x%P)*D**2n+(x*x*x%P)*D**3n;};
  const v=[];
  for(const a of A){
    const z=W*a;
    for(let i=z;i<=z+L;i++)v.push(Z+e(i));
    for(let i=z;i<z+L;i++)v.push(Z-2n*e(i+1)+BigInt(2*i+1)-U,
      Z+2n*(e(i)+e(i+1))-BigInt(2*i)+U);
  }
  const pair=new Set(),triple=new Set();
  for(let i=0;i<v.length;++i)for(let j=i;j<v.length;++j){
    pair.add(v[i]+v[j]);
    for(let k=j;k<v.length;++k){
      const x=v[i]+v[j]+v[k];assert(!triple.has(x),'actual triple collision');triple.add(x);
    }
  }
  let r=0;for(const x of pair)if(pair.has(x+1n))++r;
  assert(r>=num*(2*L-1),'actual lag record count');
  return {L,clusters:num,vertices:v.length,prime:p,triples:triple.size,records:r};
}
console.log(JSON.stringify([[2,2],[3,3],[5,3],[7,4],[10,3]].map(z=>searchModel(...z))));
