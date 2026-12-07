function run() {
  const p=65537,B=211,n=22, mod=x=>(x%p+p)%p,ctr=(x)=>{let v=mod(x);return v*2>p?v-p:v};
  const pt=(i,j)=>({i,j,v:i+B*j}), a=pt(9,5),b=pt(8,4);
  const raw=(x,y)=>(5+x.i-a.i+2*(x.j-a.j))*(3+y.i-b.i-(y.j-b.j))+20;
  const F=(x,y,z)=>mod((x.i+2*x.j)*(y.i+3*y.j)*(z.i+4*z.j)+(x.i-x.j)*(2*z.i+z.j)+(x.j+x.i)*(2*y.i-y.j)+(y.i+y.j)*(z.i+3*z.j)+z.j);
  const X=(x,z)=>mod(F(x,b,z)-F(a,b,z)),Y=(y,z)=>F(a,y,z),Q=(x,y,z)=>mod(F(x,y,z)-X(x,z)-Y(y,z));
  let situations=0,taylors=0,mixed=0,pairs=0,marked=0,identity=0,models=0,phaseChecks=0;
  const steps=new Set(), freq=new Set();let minimumMarkedFraction=1;
  function trilerp(x,y,z,h,sample){let v=0;for(let xx=0;xx<2;xx++)for(let yy=0;yy<2;yy++)for(let zz=0;zz<2;zz++)
    v+=sample(xx,yy,zz)*(xx?x:h-x)*(yy?y:h-y)*(zz?z:h-z);return mod(v);}
  for(let jx=1;jx<=9;jx+=2)for(let jy=0;jy<=8;jy+=2)for(let jz=0;jz<7;jz+=2)
  for(let low=0;low<=2;low++)for(const s of [1,2])for(const t of [1,2]){
    const r=2,step=r*s*t,W=3,xx=Array.from({length:W},(_,i)=>pt(low+i*step,jx)),yy=Array.from({length:W},(_,i)=>pt((low+1)%3+i*step,jy)),zz=Array.from({length:W},(_,i)=>pt((low+2)%3+i*step,jz));
    if([...xx,...yy,...zz].some(v=>v.i>=n))continue;
    let valid=true;for(const x of xx)for(const y of yy)for(const k of [1,311,raw(x,y)])for(let l=-W;l<=W;l++){
      phaseChecks++;if(6*Math.abs(ctr(k*l*step))>p)valid=false;
    }
    if(!valid)continue;situations++;steps.add(step);
    const kept=[];for(let ix=0;ix<W;ix++)for(let iy=0;iy<W;iy++)for(let iz=0;iz<W;iz++){const x=xx[ix],y=yy[iy],z=zz[iz];freq.add(raw(x,y));
      if((x.i+2*y.i+3*z.j+z.i+x.j*y.j)%5)kept.push([ix,iy,iz]);}
    marked+=kept.length;const keys=new Set(kept.map(u=>u.join(',')));let best=[],anchors=null;
    for(let z1=0;z1<W;z1++)for(let z2=0;z2<W;z2++){if(z1===z2)continue;pairs++;
      const ds=kept.filter(([x,y,z])=>keys.has([x,y,z1].join(','))&&keys.has([x,y,z2].join(',')));
      if(ds.length>best.length){best=ds;anchors=[z1,z2];}}
    if(!anchors)continue;minimumMarkedFraction=Math.min(minimumMarkedFraction,best.length/W**3);
    const [z1,z2]=anchors;for(const [i,j,k] of best){const x=xx[i],y=yy[j],z=zz[k],u=Q(x,y,zz[z1]),v=Q(x,y,zz[z2]);
      if(mod((z2-z1)*Q(x,y,z)-(z2-k)*u-(k-z1)*v))throw Error('true residual interpolation');
      identity++;const Z0=zz[0].i,h=step;
      if(trilerp(i*h,j*h,k*h,h,(a,b,c)=>F(xx[a],yy[b],zz[c]))!==mod(h**3*F(x,y,z)))throw Error('one trilinear model');
      models++;}}
  for(let a=0;a<8;a++)for(let b=0;b<6;b++)for(let e=0;e<5;e++)for(let f=0;f<4;f++)for(const r of [2,3])for(const s of [2,4]){
    const q=3,t=2,c=7,u=-3,v=11,w=5,i=1+(e%3),j=1+(f%2),P=(x,y)=>c+u*x+v*y+w*x*y;
    const lhs=q*r*s*t*P(a+r*(e+s*i),b+r*(f+s*j)),base=q*r*s*t*P(a+r*e,b+r*f);
    const rhs=base+t*i*(q*r**2*s**2*(u+w*b)+q*r**3*s**2*w*f)+t*j*(q*r**2*s**2*(v+w*a)+q*r**3*s**2*w*e)+t*i*j*q*r**3*s**3*w;
    if(mod(lhs-rhs))throw Error('nested bilinear Taylor');taylors++;if(e*f*i*j) mixed++;}
  if(!models||steps.size<2||freq.size<4)throw Error('degenerate reconstruction replay');
  return {prime:p,trueBoxes:situations,physicalSteps:[...steps].sort((a,b)=>a-b),trueRawFrequencies:freq.size,phaseChecks,
    distinctHeightChoices:pairs,originalMarkedSites:marked,residualInterpolations:identity,onePolynomialAgreements:models,
    minimumObservedRetainedDensity:minimumMarkedFraction,exactNestedExpansions:taylors,nonzeroCenterCrossTerms:mixed};
}
console.log(JSON.stringify(run(),null,2));
