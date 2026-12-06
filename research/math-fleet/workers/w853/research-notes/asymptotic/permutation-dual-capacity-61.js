"use strict";
const {refine}=require("./gram-even-resolvent");
const {continued}=require("./gram-continued-61");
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
 const m=q("2.544"),l=q("1.0836"),e=q("1.100"),D=q("3.923"),v=div(z,N),rt=upperRoot(v,2),mix=div(mul(m,D,z),N);
 const rawRanges={"6":[999724,1007804],"12":[999455,1012622],"25":[998889,1021014],"35":[998454,1026565],"45":[998026,1031620],"52":[997730,1034983],"53":[997688,1035456],"54":[997646,1035924],"55":[997604,1036390],"57":[997520,1037318],"58":[997479,1037775],"60":[997395,1038690],"70":[996982,1043102],"75":[996779,1045244],"80":[996576,1047333],"85":[996375,1049397],"100":[995769,1055424],"110":[995361,1059292],"126":[994714,1065299],"130":[994554,1066772],"140":[994157,1070388],"145":[993960,1072172],"160":[993372,1077447],"205":[991659,1092581],"280":[988847,1116124],"350":[986290,1136848],"400":[984538,1151079],"430":[983514,1159454],"460":[982493,1167693],"470":[982140,1170427]},pair=rawRanges[Number(z[0]*1000n/z[1])];if(Number(N)!==61||!pair)throw Error("raw range input"); const lo=q(pair[0],1e6),hi=q(pair[1],1e6);
 const raw=greater(mul(div(pow(l,2),8),sub(1,q(4,N*N))),sub(".38",mul(m,add(upperRoot(mul(2,"3.646",v),2),mul(D,v)))));
 const B=div(greater(raw,greater(q(281819000,1000000000n),q(geom.minimumRawOverlap,1000000000n))),hi),R=div(hi,lo),den=sub(1,mul(R,sub(1,B)));
 const c=continued(N,z,lo,hi,m,e,q("2.917"),D,q("16.43"),q(".391"),q("1.724"),q(".235"));
 if(den[0]<=0n){if(!c)throw Error("both interpolation bounds failed");return {lo,hi,raw,X:null,vmin2:pow(c.vmin,2),vmax2:pow(c.vmax,2),square:c.square};}
 less("oscillation denominator at "+N+"/"+q(z).join("/"),0,den);
 const X=div(mul(R,B),den);
 const priorLow=inv(upperRoot(mul(hi,X),2)),priorHigh=upperRoot(div(X,lo),2);
 const improved=refine(N,z,lo,hi,priorLow,priorHigh,m,e,q("2.917"),D,q("16.43"),q(".391"),q("1.724"),q(".235"));
 const smaller=(a,b)=>sub(a,b)[0]<=0n?a:b;
 const vl=c?greater(improved.vmin,c.vmin):improved.vmin,vh=c?smaller(improved.vmax,c.vmax):improved.vmax;
 const sq=c?(improved.square?smaller(c.square,improved.square):c.square):improved.square;
 return {lo,hi,raw,X,vmin2:pow(vl,2),vmax2:pow(vh,2),square:sq};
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
 const z=q(thousandths,1000),m=q("2.544"),D=q("3.923"),e=q("1.100"),tv=q("2.917");
 const v=bounds(BigInt(n0),z,g),vmax=upperRoot(v.vmax2,2),vmin=inv(upperRoot(inv(v.vmin2),2)),t=greater(sub(vmax,1),sub(1,vmin));
 const omega=mul(div(greater(v.raw,greater(q(281819000,1000000000n),q(g.minimumRawOverlap,1000000000n))),v.hi),div(vmin,vmax));
 const absMass=mul(m,add(tv,e));
 const oldAv=mul(div(vmax,v.lo),add(div(add(absMass,pow(m,2)),omega),div(pow(m,2),2)));
 const minimum=q(lowerThousandths,1000),smaller=(a,b)=>sub(a,b)[0]<=0n?a:b;
 const Av=v.square?smaller(oldAv,div(upperRoot(mul(n1,v.square),2),minimum)):oldAv;
 const sqDensity=v.square?smaller(mul(t,oldAv),div(v.square,minimum)):mul(t,oldAv);
 const upperSigned=add(mul(t,absMass),div(mul(v.hi,sqDensity),2)),positive=div(add(Av,upperSigned),2);
 const perturb=mul(m,upperRoot(mul(2,sqDensity),2)),G=q("1.45"),factor=q(1000001,1000000),scale=1000000000n;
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
     const direct=mul(amin,vmin);let x=greater(inv(inverse),direct);
     if(v.square){
      const coeff=Array(n).fill(0n);for(let k=0;k<n;k++)if(k!==j)coeff[Math.abs(j-k)]+=a[k];
      const res=1000n, unit=1000000000n;
      function rawDual(pen){const rank=[];for(let d=1;d<n;d++)rank.push([coeff[d]+BigInt(pen)*res*BigInt(d),d]);rank.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:a[1]-b[1]);let val=0n,en=0n;for(let h=0;h<rank.length;h++){const dx=BigInt(h+1-rank[h][1]);val+=dx*rank[h][0];en+=dx*dx;}return {val:add(q(val,unit),mul(q(pen*1000,2000000000),N,N,z)),en};}
      let lo=0,hi=2000000,ub=rawDual(0).val;while(hi-lo>1){const p=Math.floor((lo+hi)/2),f=rawDual(p);ub=smaller(ub,f.val);if(1000n*f.en>N*N*BigInt(thousandths))lo=p;else hi=p;}
      ub=smaller(ub,smaller(rawDual(lo).val,rawDual(hi).val));
      // abs(sum delta_d (sum actual a_k - sum proposed a_k)) <= 2 m eps sqrt(nL).
      const raw=add(1,div(mul(factor,q(a[j],scale),add(ub,mul(2,m,sub(factor,1),N,upperRoot(mul(N,z),2)))),N*N));
      const H=thousandths<=145?q(".467"):thousandths<=180?q(".488"):thousandths<=350?q(".633"):q(".801");
      const den=add(mul(raw,add(1,div(mul(upperSigned,z),N))),upperRoot(div(mul(H,v.square),N),2));
      x=greater(x,div(amin,den));
     }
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
  const w=Array.from({length:n},(_,j)=>costs[Math.min(j,n-1-j)]),suffix=Array(n).fill(0);
  for(let j=n-1;j>=1;j--)suffix[j]=(j+1<n?suffix[j+1]:0)+w[j];
  function dual(lambda){const v=Array.from({length:n-1},(_,k)=>[suffix[k+1]+lambda*(k+1),k+1]);v.sort((x,y)=>y[0]-x[0]||x[1]-y[1]);let mass=0n,energy=0n;
    for(let j=0;j<v.length;j++){const dx=BigInt(j+1-v[j][1]);mass+=dx*BigInt(v[j][0]);energy+=dx*dx;}
    if(mass>0n)throw Error("permutation dual orientation");return {score:add(q(lambda,1000000),q(2000n*mass,1000000n*N*N*BigInt(lowerThousandths))),energy};}
  let l=0,h=4000000;while(h-l>1){const mid=Math.floor((h+l)/2),o=dual(mid);mean=greater(mean,o.score);if(1000n*o.energy<N*N*BigInt(lowerThousandths))l=mid;else h=mid;}
  mean=greater(mean,greater(dual(l).score,dual(h).score));
  const b=q(costs[0],1000000),gain=sub(mul(2,b,mean),pow(b,2));
  if(!worstGain||sub(worstGain,gain)[0]>0n){worstGain=gain;worstGainOrder=n;}
 }
 const quant=x=>Number(q(x)[0]*10000000n/q(x)[1])/1e7;
 return {displacementLower:lowerThousandths,weightedCoefficientFloor:quant(worstGain),weightedUnits:String(worstGain[0]*10000000n/worstGain[1]),worstGainOrder,lowerOrder:n0,upperOrder:n1,qCap:thousandths,attainingUpper:where,scaleFloor:quant(inv(worst)),scaleFloorUnits:String(q(inv(worst))[0]*10000000n/q(inv(worst))[1]),positiveScaleMassUpper:Number(q(positive)[0]*1000n/q(positive)[1]+1n)/1000};
}
module.exports={mixed,bounds};
