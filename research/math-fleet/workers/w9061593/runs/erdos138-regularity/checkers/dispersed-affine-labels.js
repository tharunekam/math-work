'use strict';
function requireTrue(ok,label){if(!ok)throw Error(label);}
const mod=(x,p)=>((x%p)+p)%p;
const center=(x,p)=>{const a=mod(x,p);return 2*a>p?a-p:a;};
function prime(n){for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>=2;}
function inv(a,p){let v=1,k=p-2;while(k){if(k%2)v=mod(v*a,p);a=mod(a*a,p);k=Math.floor(k/2);}return v;}
function chunks(xs,width){
  requireTrue(xs.length>=width,'width');
  const m=Math.floor(xs.length/width),n=Math.floor(xs.length/m),r=xs.length%m,out=[];
  let j=0;for(let i=0;i<m;i++){const z=n+(i<r?1:0);out.push(xs.slice(j,j+z));j+=z;}
  requireTrue(j===xs.length&&out.every(x=>x.length>=width&&x.length<2*width),'balanced chunks');return out;
}
function byResidues(xs,step){return Array.from({length:step},(_,i)=>xs.filter((_,j)=>j%step===i)).filter(x=>x.length);}
let p=4000001;while(!prime(p))p+=2;
const N=625,W=32,L=4,q1=5,gamma=25,V=inv(q1*q1,p),shiftX=2,shiftY=3,cut=Math.floor(p/15);
const labelsX=(y)=>[mod(V*(y+shiftY),p),mod(gamma*V*(y+shiftY),p)];
const labelsY=(x)=>[mod(V*(x+shiftX),p),mod(gamma*V*(x+shiftX),p)];
const Q=(x,y)=>mod(V*(x+shiftX)*(y+shiftY),p);
const domain=(x,y)=>Math.abs(center(Q(x,y),p))<=cut&&Math.abs(center(gamma*Q(x,y),p))<=cut;
const carry=(x,y)=>{const t=Q(x,y),a=center(t,p),b=center(gamma*t,p);return (b-gamma*a)/p;};
const f=(x,y,z)=>mod((1+z)*carry(x,y)+x*y+2*x*z+3*y*z+x*y*z,p);
requireTrue(12*cut<p,'six-term local lift rule');
const samples=Array.from({length:N},(_,i)=>i),coarse=byResidues(samples,q1).flatMap(xs=>chunks(xs,W));
let mass=0,nlx=0,nly=0;
for(let t=0;t<N;t++){
  for(let d=0;d<2;d++){
    const pts=[];
    for(let s=0;s<N;s++){const x=d===0?s:t,y=d===0?t:s;if(domain(x,y)){pts.push([s,f(x,y,1)]);if(d===0)mass++;}}
    if(pts.length>2){
      const slope=mod((pts[1][1]-pts[0][1])*inv(mod(pts[1][0]-pts[0][0],p),p),p);
      if(pts.some(([x,y])=>mod(y-pts[0][1]-slope*(x-pts[0][0]),p)!==0)){if(d===0)nlx++;else nly++;}
    }
  }
}
let distinct=new Set(),boxes=0,points=0,edges=0,nonempty=0,maxLift=0,best=null;const coverage=new Uint8Array(N*N);
for(const cx of coarse)for(const cy of coarse){
  let q2=null;
  for(let s=1;s<=5;s++){
    if(cy.every(y=>labelsX(y).every(a=>Math.abs(center(q1*s*a,p))<=p/(32*L)))&&
       cx.every(x=>labelsY(x).every(a=>Math.abs(center(q1*s*a,p))<=p/(32*L)))){q2=s;break;}
  }
  requireTrue(q2,'actual affine-spectrum directions');const q=q1*q2;distinct.add(q);
  const xx=byResidues(cx,q2).flatMap(a=>chunks(a,L)),yy=byResidues(cy,q2).flatMap(a=>chunks(a,L));
  for(const xline of xx)for(const yline of yy){
    const retained=[];
    for(let i=0;i<xline.length;i++)for(let j=0;j<yline.length;j++){
      const x=xline[i],y=yline[j];coverage[x*N+y]++;points++;
      if(domain(x,y)){
        retained.push([i,j,x,y]);nonempty++;
        for(const ch of [...labelsX(y),...labelsY(x)])maxLift=Math.max(maxLift,Math.abs(center(q*ch,p)));
      }
    }
    for(const row of yline){const pts=xline.filter(x=>domain(x,row));if(pts.length>=2){
      const a=pts[0],b=pts[1],slope=mod((f(b,row,1)-f(a,row,1))*inv(mod(b-a,p),p),p);
      for(const x of pts){requireTrue(mod(f(x,row,1)-f(a,row,1)-slope*(x-a),p)===0,'x affine');edges++;}
    }}
    for(const row of xline){const pts=yline.filter(y=>domain(row,y));if(pts.length>=2){
      const a=pts[0],b=pts[1],slope=mod((f(row,b,1)-f(row,a,1))*inv(mod(b-a,p),p),p);
      for(const y of pts){requireTrue(mod(f(row,y,1)-f(row,a,1)-slope*(y-a),p)===0,'y affine');edges++;}
    }}
    boxes++;
    const dens=retained.length/(xline.length*yline.length);
    if(!best||dens>best.density){best={q,density:dens,xline,yline,retained};}
  }
}
requireTrue(points===N*N&&coverage.every(x=>x===1)&&mass===nonempty,'partition exactly');
const vals=[];
for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++)vals.push(f(best.xline[i],best.yline[j],k*best.q));
let tensorPoints=0;
for(const [i,j,x,y] of best.retained)for(let k=0;k<L;k++){
  let value=0,t=0;
  for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(let w=0;w<2;w++)
    value=mod(value+vals[t++]*(u?i:1-i)*(v?j:1-j)*(w?k:1-k),p);
  requireTrue(f(x,y,k*best.q)===value,'single dispersed-spectrum trilinear tensor');tensorPoints++;
}
console.log(JSON.stringify({p,affineLabelsPerRow:2,distinctFirstLabelsInEachOrientation:N,globalRows:N,genuinelyNonaffineX:nlx,genuinelyNonaffineY:nly,coarseStep:q1,physicalSteps:[...distinct].sort((a,b)=>a-b),completeTwoDimensionalPartition:{inputWidth:N,leaves:boxes,points,totalRetained:mass,allCheckedRowIncidences:edges,maximumLocalLabelLift:maxLift},originalTrilinearBox:{base:[best.xline[0],best.yline[0],0],widths:[best.xline.length,best.yline.length,L],step:best.q,originalPointsChecked:tensorPoints,surroundingVolume:best.xline.length*best.yline.length*L,cornerValues:vals}},null,2));
