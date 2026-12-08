// Enumerate triangle and rhombus pin frequencies on the six-distance bank determined by a pair of rhombi.
import {sixHueRhombusPoses} from "./six-hue-rhombus-calibration.mjs";
const L=24,rh=[[1,0],[-1,0],[0,1],[0,-1]];
const checked=z=>{if(!Number.isSafeInteger(z))throw Error("integer overflow");return z;};
const Q=(x,y)=>checked(checked(x*x)+checked(x*y)+checked(y*y)),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const sub=(a,b)=>a.map((r,i)=>r-b[i]),add=(a,b)=>a.map((r,i)=>r+b[i]),mul=(a,u)=>a.map(r=>r*u);
const square=(a,b)=>[Q(a[0],b[0]),2*a[0]*a[1]+a[0]*b[1]+a[1]*b[0]+2*b[0]*b[1],Q(a[1],b[1])];
const ca=[L*L,0,0],norm=p=>{const d=p.reduce((x,y)=>gcd(x,y),0)||1;return p.map(x=>x/(p.find(v=>v)<0?-d:d));};
function chart(p){const [ra,rb,rc]=p.rows[0],aa=[];
 function vertices(t){return rh.map(([u,v])=>[1,-1].map(sign=>{const yn=-sign*12*(ra*t+rc),rn=12*(-p.A*u+p.B*v+sign*(3*p.B*u+p.A*v));if(yn%rb||rn%p.den)throw Error("denominator");return 12-12*t+yn/rb+rn/p.den;}));}
 const a=vertices(0),b=vertices(1),tr=[[0,0],[L,0],[0,L],[L,L]];for(const A of tr)for(let i=0;i<4;i++){const x=[a[i][0]-A[0],b[i][0]-a[i][0]],y=[a[i][1]-A[1],b[i][1]-a[i][1]];aa.push(square(x,y));}const P=[...new Map(aa.map(r=>[r.join(','),r])).values()];if(P.length!==6)throw Error('distinct '+P.length);
 const points=[],others={};for(const a of P)for(const b of P)for(const c of P){const u=sub(add(a,ca),b),v=sub(add(a,ca),c),x=sub(mul(u,2),v).slice(0,2),y=sub(mul(v,2),u).slice(0,2);const e=norm(sub(square(x,y),mul(a,(3*L)**2)));const deg=e.findLastIndex(c=>c);if(deg<0)points.push({x,y,r:[a,b,c].map(d=>P.indexOf(d))});else if(e[deg]%5===0)others[e.join(',')]=(others[e.join(',')]||0)+1;}
 return {P,points,others};}
function bankStats(r,exception,withFourth){const {P}=r;let pts=[],den=3*L,mod5=x=>(x%5+5)%5;
if(exception){const v=exception.split(',').map(Number),g=gcd(v[0],v[1]),p=-v[0]/g,q=v[1]/g,val=(u)=>u[0]*q*q+u[1]*p*q+u[2]*p*p;
 const actual=P.map(val),l=L*q;for(let i=0;i<6;i++)for(let j=0;j<6;j++)for(let k=0;k<6;k++){const a=actual[i],u=a+l*l-actual[j],v=a+l*l-actual[k],X=2*u-v,Y=2*v-u;if(Q(X,Y)!==checked(9*l*l*a))continue;
 // All numerators are divisible by q: candidate coordinates are affine in parameter.
 if(X%q||Y%q)throw Error('nonaffine pin');pts.push({x:X/q,y:Y/q,k:mod5(X/q)+','+mod5(Y/q),v:[i,j,k]});}den=3*L*q;if(withFourth){pts=pts.filter(p=>{const [i,j,k]=p.v,w=actual.indexOf(actual[j]+actual[k]-actual[i]+l*l);if(w<0)return false;p.v.push(w);return true;});}
}else for(const p of r.points)pts.push({x:p.x[0],y:p.y[0],s:[p.x[1],p.y[1]],k:mod5(p.x[1])+','+mod5(p.y[1]),v:[...p.r]});
if(!exception&&withFourth)pts=pts.filter(p=>{const [i,j,k]=p.v,w=P.findIndex(d=>d.join(',')===add(sub(add(P[j],P[k]),P[i]),ca).join(','));if(w<0)return false;p.v.push(w);return true;});
const by={};for(const p of pts)(by[p.k]??=[]).push(p);const out={};for(const G of Object.values(by)){if(!exception&&new Set(G.map(p=>p.s.join(','))).size!==1)throw Error('nonconstant group');for(let mask=1;mask<1<<G.length;mask++){const vv=G.filter((_,i)=>mask>>i&1),w=vv.length,df=vv.flatMap((v,i)=>vv.slice(0,i).map(u=>Q(v.x-u.x,v.y-u.y))),f=Array(6).fill(0);for(const p of vv)for(const j of p.v)f[j]++;const rr=(L*den)**2;const typ=w===3&&df.every(d=>d===rr)?'T':w===4&&df.every(d=>d===rr||d===3*rr)&&df.filter(d=>d===rr).length===5?'R':null;for(const k of [String(w),...(typ?[typ]:[])]){out[k]??=Array(6).fill(0);out[k]=out[k].map((a,i)=>Math.max(a,f[i]));}}}return {num:pts.length,out};}

const totals={ordinaryCharts:0,calibratedCharts:0,genericPins:{},exceptionalPins:{}};
sixHueRhombusPoses(p=>{
 if(p.rows.length===2){totals.calibratedCharts++;return;}
 const r=chart(p);totals.ordinaryCharts++;
 // A generic triangle pin could acquire its fourth radius only at a new parameter.
 // Check every such specialization before using the rhombus frequency table.
 for(const pin of r.points){const [i,j,k]=pin.r;
  const fourth=add(sub(add(r.P[j],r.P[k]),r.P[i]),ca);
  for(const d of r.P){const eq=norm(sub(fourth,d)),degree=eq.findLastIndex(z=>z!==0);
   if(degree>=0&&eq[degree]%5===0&&!Object.hasOwn(r.others,eq.join(",")))throw Error("new exceptional fourth radius");
  }
 }
 for(const eq of [null,...Object.keys(r.others)]){
  if(eq&&eq!=="1,-30,0"&&eq!=="1,30,0")throw Error("unclassified negative-valuation root "+eq);
  const A=bankStats(r,eq,false),B=bankStats(r,eq,true);
  const ok=P=>Object.entries(P).filter(([w])=>Number(w)>=1);
  const weak=Array.from({length:6},(_,i)=>i).filter(i=>
   A.out.T[i]<=1&&A.out.R[i]<=1&&B.out.T[i]<=1&&B.out.R[i]<=2&&
   ok(A.out).every(([w,f])=>f[i]<=Math.min(Number(w),3))&&
   ok(B.out).every(([w,f])=>f[i]<=Math.min(Number(w),2)));
  if(!weak.length)throw Error("no common bounded colour");
  const hist=eq?totals.exceptionalPins:totals.genericPins, key=[eq||"identity",A.num,B.num].join("/");
  hist[key]=(hist[key]||0)+1;
 }
});
if(totals.ordinaryCharts!==16||totals.calibratedCharts!==32)throw Error("missing pose");
console.log(JSON.stringify(totals,null,2));