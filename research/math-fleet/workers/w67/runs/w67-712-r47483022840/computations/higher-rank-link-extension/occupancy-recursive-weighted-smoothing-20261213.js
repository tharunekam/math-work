"use strict";
function regression(){
  const pow=(x,n)=>BigInt(x)**BigInt(n);
  function e(w,r){let a=Array(r+1).fill(0n);a[0]=1n;for(const x of w)for(let j=r;j>0;j--)a[j]+=BigInt(x)*a[j-1];return a[r]}
  function val(w,r){let s=w.reduce((a,b)=>a+b,0);return [e(w,r),pow(s,r)-w.reduce((a,b)=>a+pow(b,r),0n)]}
  function check(c,msg){if(!c)throw Error(msg)}
  let vectors=0,pairs=0,strict=0,uniform=0,secants=0,elementary=0;
  let seed=123456789;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  for(let q=3;q<=12;q++)for(let r=3;r<=q;r++)for(let it=0;it<100;it++){
    let w=Array.from({length:q},()=>rand(13));let [E,D]=val(w,r);if(D===0n)continue;vectors++;
    let [U,V]=val(Array(q).fill(1),r);check(E*V<=U*D,"uniform");uniform++;
    for(let i=0;i<q;i++)for(let j=i+1;j<q;j++){
      let x=w[i],y=w[j],s=x+y;if(x===y)continue;let v=w.map(z=>2*z);v[i]=v[j]=s;let [N,H]=val(v,r);check(N*D>=E*H,"smooth");pairs++;if(E>0n){check(N*D>E*H,"strict");strict++}
      let rest=w.filter((_,k)=>k!==i&&k!==j),tt=rest.reduce((a,b)=>a+b,0),C=e(rest,r-2),A=e(rest,r)+BigInt(s)*e(rest,r-1),D0=pow(s+tt,r)-pow(s,r)-rest.reduce((a,b)=>a+pow(b,r),0n);
      check(BigInt(r*(r-1))*A<=C*BigInt(tt*(tt+r*s)),"elementary");elementary++;
      check(BigInt(r-1)*D0>=pow(s,r-2)*BigInt(tt*(tt+r*s)),"denominator");elementary++;
    }
  }
  for(let r=3;r<=20;r++)for(let s=2;s<=40;s++){
    let hz=[];for(let x=0;x<=Math.floor(s/2);x++)hz.push([BigInt(x*(s-x)),pow(s,r)-pow(x,r)-pow(s-x,r)]);
    for(let i=1;i<hz.length;i++){let [z1,h1]=hz[i-1],[z2,h2]=hz[i];let dz=z2-z1,dh=h2-h1;check(dh<=BigInt(r)*pow(s,r-2)*dz&&h1*dz>=z1*dh,"secant");secants++;}
  }
  return {vectors,pairs,strict,uniform,secants,elementary};
}
console.log(JSON.stringify(regression(),null,2));
