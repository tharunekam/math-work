"use strict";
// Exact rational replay of the finite constants in cutoff-28000000.md.
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function q(x,den=1n){if(Array.isArray(x))return x;let s=String(x),[a,b=""]=s.split(".");let n=BigInt(a+b),d=10n**BigInt(b.length)*BigInt(den),g=gcd(n,d);return[n/g,d/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),[0n,1n]);}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),[1n,1n]);}
function inv(x){const[a,b]=q(x);return q(b,a);}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){return mul(a,inv(b));}
function pow(a,k){const[b,c]=q(a);return q(b**BigInt(k),c**BigInt(k));}
const checks=[];function less(name,u,v){const[x,y]=sub(v,u);if(x<=0n||y<=0n)throw Error(name);checks.push(name);}

function upperRoot(x,k){const [a,b]=q(x),d=10000000000n,k0=BigInt(k);let hi=d,lo=0n;while(hi**k0*b<a*d**k0)hi*=2n;while(hi-lo>1n){const mid=(hi+lo)/2n;if(mid**k0*b>=a*d**k0)hi=mid;else lo=mid;}return q(hi,d);}
function greater(a,b){return sub(a,b)[0]>0n?a:b;}
function bounds(N,z,geom){
 const m=q("2.542"),l=q("1.0836"),e=q("1.086"),D=q("3.923"),v=div(z,N),rt=upperRoot(v,2),mix=div(mul(m,D,z),N);
 const lo=sub(1,mix),hi=add(1,mix,mul(2,m,e,".656",pow(upperRoot(v,3),2)));
 const raw=greater(mul(div(pow(l,2),8),sub(1,q(4,N*N))),sub(".38",mul(m,add(upperRoot(mul(2,"3.644",v),2),mul(D,v)))));
 const B=div(greater(raw,q(geom.minimumRawOverlap,1000000000n)),hi),R=div(hi,lo),den=sub(1,mul(R,sub(1,B)));less("oscillation denominator at "+N+"/"+q(z).join("/"),0,den);
 const X=div(mul(R,B),den);
 return {lo,hi,raw,X,vmin2:inv(mul(hi,X)),vmax2:div(X,lo)};
}
function expLower(x,n){let term=q(1),sum=q(1);for(let k=1;k<=n;k++){term=div(mul(term,x),k);sum=add(sum,term);}return sum;}

function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}

function mixed(n0,n1,thousandths,lowerThousandths,g){
 const z=q(thousandths,1000),m=q("2.542"),D=q("3.923"),e=q("1.086"),tv=q("2.917");
 const v=bounds(BigInt(n0),z,g),vmax=upperRoot(v.vmax2,2),vmin=inv(upperRoot(inv(v.vmin2),2)),t=greater(sub(vmax,1),sub(1,vmin));
 const omega=mul(div(q(g.minimumRawOverlap,1000000000n),v.hi),div(vmin,vmax));
 const absMass=mul(m,add(tv,e));
 const Av=mul(div(vmax,v.lo),add(div(add(absMass,pow(m,2)),omega),div(pow(m,2),2)));
 const upperSigned=add(mul(t,absMass),div(mul(v.hi,t,Av),2)),positive=div(add(Av,upperSigned),2);
 const perturb=mul(m,upperRoot(mul(2,t,Av),2)),G=q("1.45"),factor=q(1000001,1000000),scale=1000000000n;
 let worst=q(0),where=[],worstGain=null,worstGainOrder=null;
 for(let n=n0;n<=n1;n++){
   const a=approximate(n),N=BigInt(n);
   let maxG=0n;
   for(let j=0;j<n;j++){
     const v=a[j]*BigInt(Math.max(j,n-1-j));if(v>maxG)maxG=v;
   }
   less("natural weighted farthest endpoint "+n,mul(factor,q(maxG,scale*N)),G);
   const errorScale=div(add(mul(G,positive),perturb),N);
   const costs=[];for(let j=0;j<=Math.floor((n-1)/2);j++){
     const amin=div(q(a[j],scale),factor),
       inverse=add(div(add(1,div(mul(m,D,z),N)),amin),div(mul(2,e,upperRoot(mul(j,z),2)),N),mul(errorScale,z));
     if(sub(inverse,worst)[0]>0n){worst=inverse;where=[n,j];}
     const estimate=inv(inverse),direct=mul(amin,vmin),x=greater(estimate,direct);
     costs[j]=Number(x[0]*1000000n/x[1]);
   }
  for(let j=costs.length-2;j>=0;j--)costs[j]=Math.min(costs[j],costs[j+1]);
  let mean=q(costs[0],1000000);
  for(let j=1;j<costs.length;j++){
    const sq=BigInt((j-1)*j*(2*j-1))/6n;
    const outer=upperRoot(q(8000n*sq,N*N*BigInt(lowerThousandths)),2);
    if(sub(outer,1)[0]>=0n)break;
    mean=add(mean,mul(q(costs[j]-costs[j-1],1000000),sub(1,outer)));
  }
  const b=q(costs[0],1000000),gain=sub(mul(2,b,mean),pow(b,2));
  if(!worstGain||sub(worstGain,gain)[0]>0n){worstGain=gain;worstGainOrder=n;}
 }
 const quant=x=>Number(q(x)[0]*10000000n/q(x)[1])/1e7;
 return {displacementLower:lowerThousandths,weightedCoefficientFloor:quant(worstGain),weightedUnits:String(worstGain[0]*10000000n/worstGain[1]),worstGainOrder,lowerOrder:n0,upperOrder:n1,qCap:thousandths,attainingUpper:where,scaleFloor:quant(inv(worst)),scaleFloorUnits:String(q(inv(worst))[0]*10000000n/q(inv(worst))[1]),positiveScaleMassUpper:Number(q(positive)[0]*1000n/q(positive)[1]+1n)/1000};
}
function verify(profile,shape) {
 const N=375,upper=q("1.19601"),broad=[],mixedShelves=[];
 less("global floor comparison",upper,expLower(mul(".470",sub(pow(".625",2),q(1,256))),10));
 for(const [cap,lo] of [[470,245],[245,192],[192,181]]){
  const geometry=shape.verify(profile,N,cap),v=bounds(BigInt(N),q(cap,1000),geometry);
  const floor2=mul(pow("1.0836",2),v.vmin2);less("broad endpoint at "+lo,upper,expLower(mul(q(lo,1000),sub(floor2,q(1,256))),10));
  broad.push({cap,lo,rawOverlap:geometry.minimumRawOverlap,squaredScaleFloor:Number(floor2[0]*10000000n/floor2[1])/1e7});
 }
 for(const [cap,lo,staticUse] of [[181,151,true],[151,147,true],[150,130,false],[15,10,false]]){
  const g=shape.verify(profile,N,cap),r=mixed(N,399,cap,lo,g),gain=q(r.weightedUnits,10000000n);
  if(staticUse)less("mixed endpoint at "+lo,upper,expLower(mul(q(lo,1000),sub(gain,q(1,256))),10));
  else less("capacity shelf at "+lo,q("1.220"),gain);
  mixedShelves.push({cap,lo,rawOverlap:g.minimumRawOverlap,weightedCoefficientFloor:r.weightedCoefficientFloor,worstOrder:r.worstGainOrder});
 }
 return {orders:[375,399],broad,mixedShelves,staticFrom:".147",naturalBound:"1.19601"};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")),require("./interpolation-shape")),null,2));
