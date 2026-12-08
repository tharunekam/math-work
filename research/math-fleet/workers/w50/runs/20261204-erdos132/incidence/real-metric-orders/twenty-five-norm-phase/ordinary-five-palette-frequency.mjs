// Exact rational polynomial sieve for every one-parameter five-colour triangle/rhombus bank.
import {examine,rhombus} from "./triangle-frame-constraints.mjs";
const L=24,tri=[[1,0],[0,1],[0,-1]],rh=[[1,0],[-1,0],[0,1],[0,-1]];
const checked=z=>{if(!Number.isSafeInteger(z))throw Error("integer overflow");return z;};
const Q=(x,y)=>checked(checked(x*x)+checked(x*y)+checked(y*y)),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const sub=(a,b)=>a.map((r,i)=>r-b[i]),add=(a,b)=>a.map((r,i)=>r+b[i]),mul=(a,u)=>a.map(r=>r*u);
const square=(a,b)=>[Q(a[0],b[0]),2*a[0]*a[1]+a[0]*b[1]+a[1]*b[0]+2*b[0]*b[1],Q(a[1],b[1])];
const ca=[L*L,0,0],norm=p=>{const d=p.reduce((x,y)=>gcd(x,y),0)||1;return p.map(x=>x/(p.find(v=>v)<0?-d:d));};
function chart(p){const [ra,rb,rc]=p.rows[0],aa=[];
 function vertices(t){return rh.map(([u,v])=>[1,-1].map(sign=>{const yn=-sign*12*(ra*t+rc),rn=12*(-p.A*u+p.B*v+sign*(3*p.B*u+p.A*v));if(yn%rb||rn%p.den)throw Error("denominator");return 8-12*t+yn/rb+rn/p.den;}));}
 const a=vertices(0),b=vertices(1),tr=[[0,0],[L,0],[0,L]];for(const A of tr)for(let i=0;i<4;i++){const x=[a[i][0]-A[0],b[i][0]-a[i][0]],y=[a[i][1]-A[1],b[i][1]-a[i][1]];aa.push(square(x,y));}const P=[...new Map(aa.map(r=>[r.join(','),r])).values()];if(P.length!==5)throw Error('distinct '+P.length);
 const points=[],others={};for(const a of P)for(const b of P)for(const c of P){const u=sub(add(a,ca),b),v=sub(add(a,ca),c),x=sub(mul(u,2),v).slice(0,2),y=sub(mul(v,2),u).slice(0,2);const e=norm(sub(square(x,y),mul(a,(3*L)**2)));const deg=e.findLastIndex(c=>c);if(deg<0)points.push({x,y,r:[a,b,c].map(d=>P.indexOf(d))});else if(e[deg]%5===0)others[e.join(',')]=(others[e.join(',')]||0)+1;}
 return {P,points,others};}
function bankStats(r,exception){const {P}=r;let pts=[],den=3*L,mod5=x=>(x%5+5)%5;
if(exception){const v=exception.split(',').map(Number),g=gcd(v[0],v[1]),p=-v[0]/g,q=v[1]/g,val=(u)=>u[0]*q*q+u[1]*p*q+u[2]*p*p;
 const actual=P.map(val),l=L*q;for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){const a=actual[i],u=a+l*l-actual[j],v=a+l*l-actual[k],X=2*u-v,Y=2*v-u;if(Q(X,Y)!==checked(9*l*l*a))continue;
 // All numerators are divisible by q: candidate coordinates are affine in parameter.
 if(X%q||Y%q)throw Error('nonaffine pin');pts.push({x:X/q,y:Y/q,k:mod5(X/q)+','+mod5(Y/q),v:[i,j,k]});}den=3*L*q;
}else for(const p of r.points)pts.push({x:p.x[0],y:p.y[0],s:[p.x[1],p.y[1]],k:mod5(p.x[1])+','+mod5(p.y[1]),v:p.r});
const by={};for(const p of pts)(by[p.k]??=[]).push(p);const out={};for(const G of Object.values(by)){if(!exception&&new Set(G.map(p=>p.s.join(','))).size!==1)throw Error('nonconstant group');for(let mask=1;mask<1<<G.length;mask++){const vv=G.filter((_,i)=>mask>>i&1),w=vv.length,df=vv.flatMap((v,i)=>vv.slice(0,i).map(u=>Q(v.x-u.x,v.y-u.y))),f=Array(5).fill(0);for(const p of vv)for(const j of p.v)f[j]++;const rr=(L*den)**2;const typ=w===3&&df.every(d=>d===rr)?'T':w===4&&df.every(d=>d===rr||d===3*rr)&&df.filter(d=>d===rr).length===5?'R':null;for(const k of [String(w),...(typ?[typ]:[])]){out[k]??=Array(5).fill(0);out[k]=out[k].map((a,i)=>Math.max(a,f[i]));}}}return {num:pts.length,out};}
export {chart,L,Q,gcd,ca,norm,sub,add,checked};
if(process.argv[1]&&import.meta.url===(await import("node:url")).pathToFileURL(process.argv[1]).href){
const poses=[];examine(rhombus,5,p=>poses.push(p));const totals={genericCharts:0,exceptionalChartValues:0,specialCharts:0,degreeOneExceptions:{},genericPins:{},exceptionalPins:{}};for(const p of poses){
 if(p.rows.length===2){totals.specialCharts++;continue;}
 const r=chart(p);totals.genericCharts++;
 for(const eq of [null,...Object.keys(r.others)]){
  if(eq){if(Number(eq.split(",")[2])!==0)throw Error("nonlinear exceptional root");totals.exceptionalChartValues++;totals.degreeOneExceptions[eq]=(totals.degreeOneExceptions[eq]||0)+1;}
  const {num,out}=bankStats(r,eq),counts=eq?totals.exceptionalPins:totals.genericPins;counts[num]=(counts[num]||0)+1;
  const ok=[0,1,2,3,4].filter(j=>out.T[j]<=1&&out.R[j]<=1&&out[1][j]<=1&&Object.entries(out).filter(([k])=>+k>=2).every(([,freq])=>freq[j]<=2));
  if(!ok.length)throw Error("no common thin colour");
 }}if(totals.genericCharts!==72||totals.specialCharts!==48||totals.exceptionalChartValues!==48)throw Error("missing charts");console.log(JSON.stringify(totals));
}
