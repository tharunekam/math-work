"use strict";
const p=65537,q=12,side=156,cap=Math.floor(p/7),rem=9;
let A=0;for(let a=1;a<p;a++)if((a*q**3)%p===rem){A=a;break;}
if(!A)throw Error("coefficient");
const C=(A*q**3-rem)/p;
const mod=n=>((n%p)+p)%p;
let total=0,lines=0,nonlinear=0,affine=0,small=0;const labels=new Set();
for(let y=0;y<side;y++)for(let z=0;z<side;z++){
  labels.add(mod(A*y*z));let x0=-1,x1=-1,f0=0,f1=0,ok=true,n=0;
  for(let x=0;x<side;x++){
    const H=A*x*y*z,r=H%p;
    if(r>cap)continue;
    const f=(H-r)/p;
    total++;n++;
    if(x0<0){x0=x;f0=f;continue}
    if(x1<0){x1=x;f1=f;continue}
    if(mod((f-f0)*(x1-x0)-(f1-f0)*(x-x0))!==0)ok=false;
  }
  lines++;if(n<3)small++;else if(ok)affine++;else nonlinear++;
}
let accepted=0,withheld=0,other=0;
for(let i=1;i<=12;i++)for(let j=1;j<=12;j++)for(let k=1;k<=12;k++){
  const H=A*(q*i)*(q*j)*(q*k),raw=H%p;
  if(raw!==rem*i*j*k)throw Error("exact cubed-step residual");
  const f=(H-raw)/p;
  if(mod(f)!==mod(C*i*j*k))throw Error("incorrect trilinear output");
  if(raw<=cap)accepted++;else withheld++;
}
for(const r of [2,3,4])for(const s of [2,3])for(let y=0;y<6;y++)for(let z=0;z<6;z++)for(let u=0;u<5;u++)for(let v=0;v<5;v++)for(let i=0;i<6;i++)for(let j=0;j<6;j++){
  const t=q, B=37,G=163,D=919;
  const pol=(x,z)=>mod(A*x*z+B*x+G*z+D);
  const x0=y+t*u,z0=z+t*v;
  const lhs=mod(t*r*s*pol(x0+t*r*i,z0+t*r*j));
  const rhs=mod(t*r*s*pol(x0,z0)+s*i*mod(t**2*r**2*mod(A*z+B))+s*j*mod(t**2*r**2*mod(A*y+G))+mod(s*(r**2*(i*v+j*u)+r**3*i*j))*mod(t**3*A));
  if(lhs!==rhs)throw Error("translated bilinear identity");
  other++;
}
let freimanTests=0;
for(const y of [1,2,3,5,13,19,61,119,155])for(const z of [1,4,7,8,18,65,99,132]){
  const row=[];for(let x=0;x<side;x++){const H=A*x*y*z,rr=H%p;if(rr<=cap)row.push([x,(H-rr)/p])}
  let dp=new Map([[0,0]]);for(let step=1;step<=6;step++){
    const next=new Map();
    for(const [sum,fs] of dp)for(const [x,f] of row){let a=mod(sum+x),b=mod(fs+f);if(next.has(a)&&next.get(a)!==b)throw Error("six-Freiman violation");next.set(a,b);freimanTests++}
    dp=next;
  }
}
console.log(JSON.stringify({p,physicalStep:q,side,A,cubicStepResidue:rem,trilinearScale:C,actualDomainPoints:total,possibleDomainPoints:side**3,eachOrientation:{physicalRows:lines,globallyNonaffine:nonlinear,affine,shortRows:small,distinctBilinearLabels:labels.size,maxContextsOneAffineFunction:2*side-1},actualFreimanDynamicTransitions:freimanTests,typedLocalModel:{numberOfBoxPoints:12**3,retained:accepted,excludedByOriginalDomain:withheld},translatedNestedStepIdentities:other},null,2));
