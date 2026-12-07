"use strict";

function check(){
  const ceil=(a,b)=>(a+b-1n)/b;
  function root(n,k){
    let x=1n<<BigInt(Math.ceil(n.toString(2).length/Number(k)));
    for(;;){
      const y=((k-1n)*x+n/x**(k-1n))/k;
      if(y>=x)return x;
      x=y;
    }
  }
  function start(T,H,A,B){
    const [a,b]=T,d=A*H*b-B*a;
    return ceil(a*d+B*a*(a-b),b*d);
  }
  function successor(T,p){const [a,b]=T;return [a*(p-1n),b*p-a]}
  function insist(q){if(!q)throw Error("An exact Euler geometry check failed")}
  let endpoints=0,separations=0,preparation=0,identities=0;
  for(const l of [4n,8n,12n,20n]){
    const Y=10n**(20n*l),H=3n*10n**(31n*l)/5n;
    const J=3n*root(H**31n,20n)/5n;
    for(let u=10n;u<=30n;u++){
      const T=[Y*u,10n],n=start(T,H,8n,3n),width=root(n**9n,20n);
      insist(4n*(n+width)<13n*Y && width**20n<=n**9n && (width+1n)**20n>n**9n);
      for(const p of [n,n+width/2n,n+width]){
        const z=successor(T,p),w=successor(T,p+1n);
        insist(z[0]>=z[1]*H && z[0]<=3n*H*z[1]);endpoints++;
        const z0=start(z,J,8n,3n),w0=start(w,J,8n,3n);
        insist(z0>w0+root(w0**9n,20n));separations++;
        const [a,b]=T,[v,d]=z;
        insist((v*b-a*d)*(p*b-a)===d*a*(a-b));identities++;
      }
    }
  }
  for(const L of [600,1000,1800,2400]){
    for(const h of [140,145,148,150]){
      const M=Math.floor(L*h/100),N=Math.floor(M*h/100);
      const Y=1n<<BigInt(L),H=1n<<BigInt(M),J=1n<<BigInt(N);
      for(let part=0n;part<12n;part++){
        const T=[(12n+part)*Y+1n,12n],n=start(T,H,3n,2n),width=1n<<BigInt(Math.ceil(9*(L+2)/20));
        insist(n<4n*Y && width**20n>=n**9n);
        for(const p of [n,n+width/2n,n+width]){
          const z=successor(T,p),w=successor(T,p+1n);
          insist(z[0]>=z[1]*H && z[0]<=2n*H*z[1]);
          const zs=start(z,J,3n,2n),ws=start(w,J,3n,2n);
          insist(zs>ws+(1n<<BigInt(Math.ceil(9*(M+2)/20))));preparation++;
        }
      }
    }
  }
  insist((31n**55n)*(4n**11n)*(3n**20n)>(20n**55n)*(13n**11n)*(5n**20n));
  insist(20n*15n**8n>31n*14n**8n);
  let directions=0;
  for(let v=3n;v<=128n;v++){
    const z=100000n*v,h=4n;
    for(const sign of [-1n,1n]){
      for(const offset of [-1n,0n,1n]){
        const x=z+sign*2n*h+offset;
        const lo=sign>0n?x-3n*h:x,hi=sign>0n?x:x+3n*h;
        insist(lo<=z-h/4n && hi>=z);directions++;
      }
    }
  }
  return {preparationCandidateChecks:preparation,tailCandidateEndpoints:endpoints,tailSuccessorSeparations:separations,exactEulerIdentities:identities,
    exactHeightOverhead:"(13/4)*(5/3)^(20/11) < (31/20)^5",scaleCoverage:"(15/14)^8 > 31/20",minimumTailRatio:"40/39",directionalCylinderContainments:directions,
    scope:"Finite integer witnesses for bin geometry and endpoint constants. Infinite inputs are cited analytic and metric theorems."};
}

console.log(JSON.stringify(check(), null, 2));
