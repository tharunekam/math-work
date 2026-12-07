"use strict";
// Native exact finite-field and integer audit. No dependencies.
function check(ok,msg){if(!ok)throw Error(msg);}
function factors(n){const a=[];for(let i=2;i*i<=n;i++)if(n%i===0){a.push(i);while(n%i===0)n/=i;}if(n>1)a.push(n);return a;}
function field(p,d){
  const N=p**d, M=N-1, fac=factors(M), powers=Array.from({length:d},(_,i)=>p**i);
  const unpack=v=>powers.map(t=>Math.floor(v/t)%p);
  const pack=v=>v.reduce((s,x,i)=>s+((x%p+p)%p)*powers[i],0);
  function add(a,b){const x=unpack(a),y=unpack(b);return pack(x.map((z,i)=>z+y[i]));}
  let f;
  function slow(a,b){const x=unpack(a),y=unpack(b),z=Array(2*d).fill(0);
    for(let i=0;i<d;i++)for(let j=0;j<d;j++)z[i+j]+=x[i]*y[j];
    for(let k=2*d-2;k>=d;k--){const c=z[k]%p;for(let j=0;j<d;j++)z[k-d+j]-=c*f[j];}
    return pack(z.slice(0,d));
  }
  function pow(x,k){let v=1;for(;k;k=Math.floor(k/2),x=slow(x,x))if(k%2)v=slow(v,x);return v;}
  let code=0;
  for(let c=1;c<N;c++)if(c%p){
    f=unpack(c);if(pow(p,M)===1 && fac.every(l=>pow(p,M/l)!==1)){code=c;break;}
  }
  check(code>0,"primitive modulus");
  const exp=new Int32Array(M),log=new Int32Array(N).fill(-1);
  let x=1;for(let i=0;i<M;i++){
    check(log[x]<0,"primitive cycle");exp[i]=x;log[x]=i;
    const z=unpack(x);const top=z[d-1];x=pack(z.map((_,j)=>(j?z[j-1]:0)-top*f[j]));
  }
  check(x===1,"cycle closure");
  const mul=(a,b)=>(a&&b)?exp[(log[a]+log[b])%M]:0;
  const fp=(a,k)=>a?exp[(log[a]*k)%M]:0;
  return {N,M,code,add,mul,fp,exp,log};
}
function audit(p,e,m,kind,h){
  const s=p**e,Q=s**m,hdeg=kind==="quartic"?4:3,F=field(p,hdeg*e*m),M=F.M;
  const v=kind==="quartic"?M/(Q-1):M;let theta=0,t=0;
  if(kind==="quartic"){
    for(let x=1;x<F.N;x++)if(F.fp(x,s*s)!==x &&
       F.mul(F.add(x,2%p),F.fp(x,s))===(p-2)%p){theta=x;break;}
    check(theta>0,"quartic theta");t=F.log[F.add(theta,2%p)]%v;
  }else{
    const lambda=F.exp[M/3];
    for(let x=1;x<F.N;x++)if(F.fp(x,s)===F.mul(lambda,x)){theta=x;break;}
    check(theta>0&&F.fp(theta,Q)!==theta,"cubic theta");t=(M-F.log[lambda])%v;
  }
  const base=[0];for(let a=0;a<Q-1;a++)base.push(F.exp[a*(M/(Q-1))]);
  const C=new Set(base.map(a=>F.log[F.add(theta,a)]%v));if(kind==="quartic")C.add(0);
  check(C.size===Q+(kind==="quartic"?1:0),"chart size");
  function b3(row,mod){const seen=new Set();for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const z=(row[i]+row[j]+row[k])%mod;check(!seen.has(z),"triple duplicate");seen.add(z);
  }}
  b3([...C],v);const nxt=x=>(s*x+t)%v;
  for(const x of C)check(C.has(nxt(x)),"affine closure");
  const visited=new Set(),A=[],res=new Set(),cycles=[];let starts=0;
  for(const x of C)if(!visited.has(x)){const o=[];let y=x;
    while(!visited.has(y)){visited.add(y);o.push(y);y=nxt(y);}
    check(y===x,"closed orbit");cycles.push(o.length);
    for(let j=0;j+h<o.length;j+=h+1){let a=o[j]||v;starts++;
      for(let z=0;z<=h;z++){check(a%v===o[j+z]&&!res.has(a%v),"physical lift");
        A.push(a);res.add(a%v);a=s*a+t;}
    }
  }
  A.sort((a,b)=>a-b);b3(A,Infinity);const D=new Set();
  for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)D.add(A[i]-A[j]);
  const missing=[...D].filter(d=>d%s || !D.has(d/s)).length;
  check(missing<=starts*A.length,"missing gap budget");check(D.size===A.length*(A.length-1)/2,"Sidon labels");
  return {s,Q,v,kind,h,cycles:cycles.sort((a,b)=>a-b),sites:A.length,starts,missing,diameter:A.length?A.at(-1)-A[0]:0};
}
module.exports = {field};
if (require.main === module) for(const z of [[3,1,1,"quartic",2],[3,1,3,"quartic",2],[5,1,1,"quartic",2],
 [7,1,1,"quartic",2],[3,2,1,"quartic",2],[11,1,1,"quartic",2],[2,2,1,"cubic",1],[2,2,2,"cubic",2]])
 console.log(JSON.stringify(audit(...z)));
