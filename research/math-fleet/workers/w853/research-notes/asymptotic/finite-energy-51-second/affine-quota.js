"use strict";
const assert=require("node:assert/strict");
const U=10000000,J=1000000000,D=32;
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
function safe(x){assert(Number.isSafeInteger(x));return x;}
function exactNumber(x){const n=safe(Number(x));assert(BigInt(n)===x);return n;}
function domain(n,L,fixed){
 const f=Array(n).fill(null);f[0]=0;
 for(const [d,j] of fixed){if(!(0<d&&d<n&&0<j&&j<n&&f[d]===null))throw Error("bad assignment");f[d]=j;}
 const F=[],ix=[],known=new Set();
 for(let i=0;i<n;i++)if(f[i]!==null){assert(!known.has(f[i]));known.add(f[i]);F.push(i);}else ix.push(i);
 const vals=Array.from({length:n},(_,i)=>i).filter(i=>!known.has(i)),T=f.reduce((t,x,i)=>t+i*i,0)-L/2-F.reduce((t,i)=>t+i*f[i],0);
 if(!Number.isInteger(T))return null;
 const positive=ix.reduce((s,i,h)=>s+i*vals[h],0),negative=ix.reduce((s,i,h)=>s+i*vals[vals.length-1-h],0);
 if(T>positive||T<negative)return null;
 const lo=f.slice(),hi=f.slice();
 for(const i of ix){
  lo[i]=n;hi[i]=0;const di=ix.filter(j=>j!==i);
  for(const j of vals){
   const a=vals.filter(v=>v!==j),max=di.reduce((s,d,l)=>s+d*a[l],0),min=di.reduce((s,d,l)=>s+d*a[a.length-1-l],0);
   if(i*j+max>=T&&i*j+min<=T){lo[i]=Math.min(lo[i],j);hi[i]=Math.max(hi[i],j);}
  }if(hi[i]<lo[i])return null;
 }
 function lower(coeff) {
  const fixedSum=F.reduce((s,i)=>safe(s+coeff[i]*f[i]),0);
  if(!ix.length)return fixedSum;
  const c=ix.map(i=>coeff[i]),range=Math.max(...c)-Math.min(...c)+1;
  let left=-D*range,right=D*range,best=-Infinity;
  while(left<=right){
   const h=Math.floor((left+right)/2),sorted=ix.map(i=>[safe(D*coeff[i]-h*i),i]).sort((a,b)=>b[0]-a[0]||a[1]-b[1]);
   let z=safe(h*T),moment=0;
   for(let t=0;t<sorted.length;t++){z=safe(z+safe(sorted[t][0]*vals[t]));moment+=sorted[t][1]*vals[t];}
   best=Math.max(best,z);
   if(T-moment>0)left=h+1;else if(T-moment<0)right=h-1;else break;
  }
  const a=Math.ceil(best/D);assert(BigInt(a)*BigInt(D)>=BigInt(best));return safe(a+fixedSum);
 }
 const center=f.slice();for(let i=0;i<ix.length;i++)center[ix[i]]=vals[i];return {n,L,lo,hi,center,lower,upper:c=>-lower(c.map(x=>-x))};
}
function compare(anchor,dom,logBounds,centered=true,spectral=true,primitive=true){
 const a=anchor,n=a.n,g=a.groups.length,seg=a.seg,w=a.w,docs=[],planes=new Array(n).fill(0),BLo=[],BHi=[];
 assert(dom.n===n&&a.profileScale===1&&a.groups.every(k=>k>=2));const muLo=(i,k)=>a.all[g*i+k][0],muHi=(i,k)=>a.all[g*i+k][1];
 let constant=a.base*(J/U);
 const logFloor=(x,y)=>exactNumber(floor(BigInt(J)*logBounds(BigInt(x),BigInt(y))[0],1n<<70n));
 for(let i=0;i<n;i++){
  BLo[i]=[];BHi[i]=[];
  for(let k=0;k<g;k++){
   const c=Array(n).fill(0);for(let j=0;j<n;j++)if(seg[j]===k)c[Math.abs(i-j)]+=w[j];
   const b0=a.all[g*i+k][2],lo=Math.max(1,dom.lower(c)),hi=dom.upper(c);
   assert(lo<=hi);BLo[i][k]=lo;BHi[i][k]=hi;
   const A=logFloor(lo,b0),B=logFloor(hi,b0),ml=BigInt(muLo(i,k)),mh=BigInt(muHi(i,k));
   constant+=exactNumber(floor(BigInt(A)*(A>=0?ml:mh),BigInt(U)));
   if(hi===lo)continue;assert(B>=A);
   const top=ml*BigInt(B-A),den=BigInt(U)*BigInt(hi-lo);
   constant+=exactNumber(floor(-top*BigInt(lo),den));
   for(let d=1;d<n;d++)if(c[d])planes[d]+=exactNumber(floor(top*BigInt(c[d]),den));
  }
 }
 const chord=safe(constant+dom.lower(planes)),prim=primitive?require("./affine-primitive").lower(a,dom,BLo,logBounds):chord;let logits=Math.max(chord,prim);
 const m=Array(g).fill(0);
 for(let i=0;i<n;i++)for(let k=0;k<g;k++){
  let mn=Infinity;for(let j=0;j<n;j++)if(seg[j]===k)mn=Math.min(mn,w[j]*dom.lo[Math.abs(i-j)]);
  m[k]+=exactNumber(floor(BigInt(muLo(i,k))*BigInt(mn),BigInt(BHi[i][k])));
 }
 const Bc=Array.from({length:n},(_,i)=>{let b=Array(g).fill(0);for(let j=0;j<n;j++)b[seg[j]]+=w[j]*dom.center[Math.abs(i-j)];return b;});
 const C=1000n;
 function centeredColumn(j){
  const g=seg[j],low=Array(n).fill(0),high=Array(n).fill(0);
  let baseLow=0,baseHigh=0,error=0;
  function add(d,s,t){low[d]+=exactNumber(floor(s,t));high[d]-=exactNumber(floor(-s,t));}
  for(let i=0;i<n;i++){
   const d=Math.abs(i-j),f=BigInt(dom.center[d]),v=BigInt(w[j]),b=BigInt(Bc[i][g]),l=BigInt(BLo[i][g]),h=BigInt(BHi[i][g]),m0=BigInt(muLo(i,g)),m1=BigInt(muHi(i,g));
   baseLow+=exactNumber(floor(C*m0*v*f,b));baseHigh-=exactNumber(floor(-C*m1*v*f,b));
   const top=C*(m0*l+m1*h)*v,den=2n*l*h;
   add(d,top,den);
   for(let t=0;t<n;t++)if(seg[t]===g)add(Math.abs(i-t),-top*f*BigInt(w[t]),den*b);
   const left=BigInt(dom.lo[d])*b-f*h,right=BigInt(dom.hi[d])*b-f*l,abs=x=>x<0n?-x:x,mag=abs(left)>abs(right)?abs(left):abs(right);
   error-=exactNumber(floor(-C*(m1*h-m0*l)*v*mag,den*b));
  }
  return [Math.floor((baseLow+dom.lower(low)-error)/1000),Math.ceil((baseHigh+dom.upper(high)+error)/1000)];
 }
 const E=[];let charge=0,feasible=true,worst=0;
 for(let j=0;j<n;j++){
  const k=seg[j],low=Array(n).fill(0),high=Array(n).fill(0);
  for(let i=0;i<n;i++){
   const d=Math.abs(i-j);
   low[d]+=exactNumber(floor(BigInt(muLo(i,k))*BigInt(w[j]),BigInt(BHi[i][k])));
   high[d]-=exactNumber(floor(-BigInt(muHi(i,k))*BigInt(w[j]),BigInt(BLo[i][k])));
  }
  let left=dom.lower(low),right=dom.upper(high);
  if(centered){const [l,h]=centeredColumn(j);left=Math.max(left,l);right=Math.min(right,h);}assert(left<=right);
  const eLo=U-right,eHi=U-left,x=Math.max(Math.abs(eLo),Math.abs(eHi));
  E.push([eLo,eHi,x]);worst=Math.max(worst,x);
 }
 const shared=[];
 for(let k=0;k<g;k++){
  const cols=Array.from({length:n},(_,j)=>j).filter(j=>seg[j]===k),coupled=require("./coupled-columns").form(a,dom,BLo,BHi,k,cols,E),minE=Math.min(...cols.map(j=>E[j][0])),maxE=Math.max(...cols.map(j=>E[j][1]));
  let denom=m[k]>0&&minE>=-m[k]?m[k]:0,mark=0;
  if(spectral){
   let weight=Infinity;
   for(let u=0;u<cols.length;u++)for(let v=u+1;v<cols.length;v++){
    const j=cols[u],h=cols[v];let b=0;
    for(let i=0;i<n;i++)b+=exactNumber(floor(BigInt(muLo(i,k))*BigInt(w[j])*BigInt(w[h])*BigInt(dom.lo[Math.abs(i-j)])*BigInt(dom.lo[Math.abs(i-h)]),BigInt(BHi[i][k])**2n));
    weight=Math.min(weight,b);
   }
   mark=cols.length*weight;
   if(mark>0&&maxE-minE<=mark)denom=Math.max(denom,mark);
  }
  shared.push([m[k],mark,denom]);
  const tightened=require("./entropy-repair").charged(a,dom,BHi,k,cols,E,m[k],mark,coupled);
  if(tightened===null){feasible=false;continue;}charge+=tightened;
 }
 dom.forms=feasible?[{offset:constant-charge,coeff:planes},{offset:dom.primitiveForm.offset-charge,coeff:dom.primitiveForm.coeff}]:[];const lower=safe(logits-charge);
 return {lower,logits,chord,prim,charge,worst,shared,feasible,unit:J,strict:feasible&&BigInt(256*n*n)*BigInt(lower)>BigInt(J*dom.L)};
}
module.exports={domain,compare};
