'use strict';
function agcd(a,b){return b?agcd(b,a%b):Math.abs(a);}
function safe(n){if(!Number.isSafeInteger(n))throw Error('integer overflow');return n;}
function frac(a,b=1){if(!b)throw Error('zero denominator');safe(a);safe(b);
 const g=agcd(a,b)*(b<0?-1:1);return [a/g,b/g];}
function plus(a,b,s=1){return frac(safe(a[0]*b[1])+s*safe(b[0]*a[1]),safe(a[1]*b[1]));}
function times(a,b){return frac(safe(a[0]*b[0]),safe(a[1]*b[1]));}
function div(a,b){return times(a,[b[1],b[0]]);}
function factSquare(n){let s=1;for(let p=2;p*p<=n;p++)while(n%(p*p)===0){s*=p;n/=p*p;}return [s,n];}
function rationalChart(pattern,solution){
 const lengths=solution.lengths.map(s=>frac(...s.split('/').map(Number))),N=(1+Math.sqrt(1+8*pattern.length))/2;
 const D=Array.from({length:N},()=>Array(N).fill(null));
 let k=0;for(let i=0;i<N;i++){D[i][i]=frac(0);for(let j=i+1;j<N;j++)D[j][i]=D[i][j]=lengths[pattern[k++]];}
 const U=D[0][1];if(U.join()!=='1,1')throw Error('initial edge must be unit');
 const X=D.map((row,i)=>times(plus(plus(U,row[0]),row[1],-1),frac(1,2)));
 const height=D.map((row,i)=>plus(row[0],times(X[i],X[i]),-1));
 const j=height.findIndex(h=>h[0]>0);if(j<0)throw Error('collinear input');
 const [a,b]=height[j],[s,t]=factSquare(safe(a*b));
 const yj=frac(s,b),twice=times(frac(2*t),yj);
 const Y=D.map((row,i)=>div(plus(plus(plus(row[0],D[0][j]),row[j],-1),times(frac(2),times(X[i],X[j])),-1),twice));
 const den=[...X,...Y].reduce((d,q)=>safe(d/agcd(d,q[1])*q[1]),1);
 const pts=X.map((q,i)=>[safe(q[0]*(den/q[1])),safe(Y[i][0]*(den/Y[i][1]))]);
 const actual=new Set();
 for(let i=0;i<N;i++)for(let j=0;j<i;j++){
   const x=pts[i][0]-pts[j][0],y=pts[i][1]-pts[j][1],dd=safe(x*x+t*y*y);
   if(safe(dd*D[i][j][1])!==safe(D[i][j][0]*den*den))throw Error('chart distance');
   actual.add(dd);
 }
 const gcd=pts.flat().reduce(agcd,0)||1;
 return {metric:t,points:pts.map(p=>p.map(x=>x/gcd)),palette:[...actual].map(x=>x/(gcd*gcd)).sort((a,b)=>a-b)};
}
function triangular(c){
 if(c.metric!==3)throw Error('unexpected metric');
 let best;
 for(let i=0;i<c.points.length;i++)for(let j=0;j<i;j++){
   const u=c.points[i][0]-c.points[j][0],v=c.points[i][1]-c.points[j][1];
   const points=c.points.map(([x,y])=>{const a=u*x+3*v*y,b=u*y-v*x;return [a-b,2*b];});
   const g=points.flat().reduce(agcd,0);
   const current=points.map(p=>p.map(x=>x/g));
   const palette=c.palette.map(d=>safe(d*(u*u+3*v*v))/(g*g));
   if(!palette.every(Number.isSafeInteger))throw Error('nonintegral palette');
   if(!best||palette.at(-1)<best.palette.at(-1))best={pattern:c.pattern,solution:c.solution,points:current,palette};
 }
 return best;
}
function charts(patterns,solutions){
 const out=[];for(let i=0;i<patterns.length;i++)for(let j=0;j<solutions[i].length;j++){
  const s=solutions[i][j];if(s.f===null)out.push({pattern:i,solution:j,...rationalChart(patterns[i],s)});
 }return out.map(triangular);
}
module.exports={charts,rationalChart,triangular};
if(require.main===module){
 const fs=require('fs');
 const p=JSON.parse(fs.readFileSync(process.argv[2],'utf8')),s=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
 console.log(JSON.stringify(charts(p.patterns,s),null,1));
}
