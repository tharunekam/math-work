'use strict';
function replay(){
  const assert=(v,m)=>{if(!v)throw Error(m)};
  let configs=0, identities=0, comparisons=0, zeroChecks=0;
  const add=(x,y)=>[x[0]+y[0],x[1]+y[1]], sub=(x,y)=>[x[0]-y[0],x[1]-y[1]];
  const mul=(x,y,D)=>[x[0]*y[0]+D*x[1]*y[1],x[0]*y[1]+x[1]*y[0]];
  const sign=(x,D)=>{const [a,b]=x;if(a===0n)return b>0n?1:b<0n?-1:0;if(b===0n)return a>0n?1:-1;if((a>0n)===(b>0n))return a>0n?1:-1;const d=a*a-D*b*b;assert(d!==0n,"nonsquare control");return (d>0n)===(a>0n)?1:-1;};
  const sq=(A,i,j,D)=>{const u=sub(A[i][0],A[j][0]),v=sub(A[i][1],A[j][1]);return add(mul(u,u,D),mul(v,v,D));};
  for(const D of [2n,3n,5n,6n,7n,10n,11n,13n])for(let k=2n;k<=7n;k++)for(let seed=0n;seed<13n;seed++){
    // z=sqrt(D)/k; theta=m*z=s*sqrt(D) with m=s*k.
    const s=2n+seed%5n,m=s*k;
    const raw=Array.from({length:5},(_,i)=>Array.from({length:2},(_,j)=>{
      const t=BigInt(2*i+j);return {a:(seed*7n+t*11n)%31n-15n,b:(seed*13n+t*5n)%23n-11n,d:2n+(seed+t)%7n};
    }));
    const den=raw.flat().reduce((a,v)=>a*v.d,1n);
    // Original coordinate multiplied by k*den in basis 1,sqrt(D).
    const old=raw.map(row=>row.map(v=>[v.a*k*(den/v.d),v.b*(den/v.d)]));
    // N(X) = c*(a/d+b/d*z), written at theta=m*z; c=m*den.
    const newPoly=raw.map(row=>row.map(v=>[v.a*m*(den/v.d),v.b*(den/v.d)]));
    const fresh=newPoly.map(row=>row.map(v=>[v[0],v[1]*s]));
    for(let i=0;i<5;i++)for(let j=0;j<2;j++){assert(fresh[i][j][0]===s*old[i][j][0]&&fresh[i][j][1]===s*old[i][j][1],"coordinate identity");identities++;}
    const d0=[],d1=[];
    for(let i=0;i<5;i++)for(let j=0;j<5;j++){
      const a=sq(old,i,j,D),b=sq(fresh,i,j,D),q=sq(newPoly,i,j,D*s*s);
      assert(b[0]===s*s*a[0]&&b[1]===s*s*a[1],"squared-distance identity");
      assert(q[0]===b[0]&&s*q[1]===b[1],"monic remainder transport");
      assert((sign(a,D)===0)===(sign(b,D)===0),"zero profile");
      zeroChecks++;identities+=2;d0.push(a);d1.push(b);
    }
    for(let i=0;i<25;i++)for(let j=0;j<25;j++){
      assert(sign(sub(d0[i],d0[j]),D)===sign(sub(d1[i],d1[j]),D),"exact order");comparisons++;
    }configs++;
  }
  return {configurations:configs,identities,comparisons,zeroChecks,failures:0,method:"BigInt arithmetic and exact signs in Q(sqrt(D)); integer-polynomial reduction modulo X^2-s^2*D"};
}
console.log(JSON.stringify(replay(),null,2));
