'use strict';

function allPrimePowerModels(maximumAbsJ) {
  const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t}return Math.abs(a)}, rows=[];
  function factors(n){const out=[];for(let p=2;p*p<=n;p+=(p===2?1:2)){if(n%p)continue;let e=0;do{n/=p;e++}while(n%p===0);out.push([p,e])}if(n>1)out.push([n,1]);return out;}
  let divisions=0,numIndices=0;const split={};
  for(let j=-maximumAbsJ;j<=maximumAbsJ;j++){
    if(j===0||j===-1)continue;numIndices++;
    const J=j*(j+1),K=2*j+1,bound=Math.abs(K);
    for(let h=1;h<=bound;h++) {
      if(K%h)continue;const fh=factors(h);if(fh.length>1)continue;
      const maxProduct=4*h*bound-1;
      for(let r=1;r<=maxProduct;r++){
        if(gcd(r,h)!==1)continue;
        for(let t=1;r*t<=maxProduct;t++){
          for(const eps of [-1,1]){
            const c=Math.abs(eps*r*r*t-2);if(c===0||c<5)continue;
            const packs=h===1?factors(c):fh;
            for(const [p,e] of packs){if(p===2)continue;
              for(let m=p, ex=1;m<=c&&c%m===0;m*=p,ex++){
                if(ex%2===0||m<5||m%(h*h)||gcd(r,m/h)!==1||p===3&&ex===1)continue;
                divisions++;
                const g=h*r,M=m/h;
                const mb=BigInt(m), gb=BigInt(g),tb=BigInt(t),rb=BigInt(r),Mb=BigInt(M);
                const D=4n*mb*BigInt(J)+gb*BigInt(K);if(!D)continue;
                const T=tb*Mb**2n+BigInt(eps),A=(T*T-1n)/mb;
                const Etop=gb**2n*A-4n*mb, Ebot=4n*mb**2n;
                if(Etop>(D<0n?-D:D)*Ebot||Etop%Ebot)continue;const E=Etop/Ebot;
                if(E<=0n||E===A||BigInt(D)%E||(BigInt(D)+gb**2n*E*BigInt(J))%(mb*E))continue;
                const a=Number(A%E), b=Number(E);if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b))throw Error("gcd");
                if(gcd(a,b)!==1)continue;
                const row={j,m,p,h,g,T:T.toString(),A:A.toString(),E:E.toString()};
                rows.push(row);split[j]=(split[j]||0)+1;
              }
            }
          }
        }
      }
    }
  }
  return {maximum_abs_index:maximumAbsJ,signed_indices:numIndices,multiple_tests:divisions,models:rows.length,counts:split,rows};
}
const fs = require('node:fs');
const path = require('node:path');
const earlier = JSON.parse(fs.readFileSync(path.join(__dirname,'prescribed-orbits.json'),'utf8'));
const key = x => [x.j,x.m,x.g,x.T,x.A,x.E].join(',');
const known = new Set(earlier.signed_index_orbits.map(x=>key(x.row)));
const result = allPrimePowerModels(128);
for(const row of result.rows){
  if(!known.has(key(row)))throw Error('uncertified primitive curve');
}
result.all_models_in_prior_exact_orbit_check = true;
process.stdout.write(JSON.stringify(result,null,2)+'\n');
