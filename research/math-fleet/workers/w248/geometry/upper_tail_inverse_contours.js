#!/usr/bin/env node
'use strict';
const {inverseCandidates}=require('./terminal_inverse_contours.js');
const {inversePartial,traceEmbed}=require('./terminal_partial_inverse_contours.js');

// 0 outside, 1 right exterior, 2 at the selected true rank, 3 deeper.
// The objective is number of 1 minus number of 2, at fixed number of 2 or 3.
function bandTable(limit,reflected=false){
 const nstate=400,INF=10000,flag=(a,b)=>a===2&&b!==1?4:a,dec=u=>u===4?2:u,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 function ok(a,b,u,v){const q=[b,dec(u),dec(v)];
 if(a===0)return !q.includes(2)&&!q.includes(3);
 if(a===1)return q.includes(0)&&q.includes(2)&&!q.includes(3)&&!(u===4&&v===4);
 if(a===2)return q.includes(1)&&!q.includes(0);
 return q.every(z=>z>=2);
 }
 const R=Array.from({length:nstate},()=>[]);
 const w=c=>c===1?1:c===2?-1:0;
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let u=0;u<5;u++)for(let v=0;v<5;v++){
 const z=enc(a,b,u,v);for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 if(!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
 R[z].push([enc(c,d,flag(b,a),flag(e,f)),enc(e,f,flag(d,c),flag(a,b))]);}}
 let D=Array.from({length:nstate},()=>new Int32Array(limit+1).fill(INF));for(const u of [0,1])for(const v of [0,1])D[enc(0,0,u,v)][0]=0;
 let it=0;for(;it<60;it++){let diff=0;const E=Array.from({length:nstate},()=>new Int32Array(limit+1).fill(INF));
 for(let z=0;z<nstate;z++){const p=Math.floor(z/25),a=p>>2,b=p%4,h=(a>=2)+(b>=2),v=w(a)+w(b),row=E[z];
 for(const [i,j]of R[z])for(let x=0;x+h<=limit;x++)if(D[i][x]<INF)for(let y=0;x+y+h<=limit;y++){if(D[j][y]===INF)continue;const t=D[i][x]+D[j][y]+v;if(t<row[x+y+h])row[x+y+h]=t;}
 for(let k=0;k<=limit;k++)if(row[k]!==D[z][k])diff++;
 }D=E;if(!diff)break;}
 if(!reflected)return {it,min:[...D[0]],D:D.map(row=>[...row])};
 const T1=Array(limit+1).fill(INF),T2=T1.slice();
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 const x=flag(f,e),y=flag(c,d),h=(a>=2)+(b>=2),p=w(a)+w(b);if(!ok(a,b,x,x)||!ok(b,a,y,y))continue;const i=enc(c,d,flag(b,a),flag(e,f)),j=enc(e,f,flag(d,c),flag(a,b));
 for(let l=0;2*l+h<=limit;l++)if(D[i][l]<INF)for(let r=0;2*(l+r)+h<=limit;r++)if(D[j][r]<INF){const k=2*(l+r)+h;T1[k]=Math.min(T1[k],p+2*(D[i][l]+D[j][r]));}}
 for(let a=0;a<4;a++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 const h=2*(a>=2),p=2*w(a);if(!ok(a,a,flag(c,d),flag(e,f)))continue;const i=enc(c,d,flag(a,a),flag(d,c)),j=enc(e,f,flag(a,a),flag(f,e));
 for(let l=0;2*l+h<=limit;l++)if(D[i][l]<INF)for(let r=0;2*(l+r)+h<=limit;r++)if(D[j][r]<INF){const k=2*(l+r)+h;T2[k]=Math.min(T2[k],p+2*(D[i][l]+D[j][r]));}}
 return {it,min:[...D[0]],sym:T1.map((x,i)=>Math.min(x,T2[i])),T1,T2};
}

function negativeBand(maxF=16,deficitLimit=-1){
 const {D}=bandTable(Math.ceil(maxF/2)+1,false),canon=m=>m.find(x=>x!==0)<0?m.map(x=>-x):m;
 const I=[1,0,0,1],S=[0,1,-1,0],T=e=>[1,e,0,1];
 const mul=(a,b)=>canon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);
 const rho=m=>mul(S,canon([m[0],-m[1],-m[2],m[3]]));
 const flag=(a,b)=>a===2&&b!==1?4:a,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 const W=a=>a===1?1:a===2?-1:0;
 function ok(a,b,u,v){const n=[b,u===4?2:u,v===4?2:v];if(a===0)return !n.includes(2)&&!n.includes(3);if(a===1)return n.includes(0)&&n.includes(2)&&!n.includes(3)&&!(u===4&&v===4);if(a===2)return n.includes(1)&&!n.includes(0);return n.every(x=>x>=2);}
 const key=A=>A.map(m=>m.join(',')).sort().join(';'),memo=new Map;
 function roots(eps){const C=mul(S,T(eps)),E=mul(mul(C,S),T(eps));return[C,E];}
 function rec(z,k,budget,eps){const mk=[z,k,budget,eps].join('/');if(memo.has(mk))return memo.get(mk);
  const pair=Math.floor(z/25),a=Math.floor(pair/4),b=pair%4,u=Math.floor(z/5)%5,v=z%5,hh=(a>=2)+(b>=2),p=W(a)+W(b),o=new Map;
  if(budget<D[z][k])return [];if(k===0)return budget===D[z][k]?[[]]:[];if(a===0&&b===0)return [];const [C,E]=roots(eps);
  for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
   if(!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
   const i=enc(c,d,flag(b,a),flag(e,f)),j=enc(e,f,flag(d,c),flag(a,b));
   for(let h=0;h<=k-hh;h++){const l=k-hh-h;for(let px=D[i][h];px<=budget-p-D[j][l];px++){
   for(const x of rec(i,h,px,-eps))for(const y of rec(j,l,budget-p-px,-eps)){const F=[...(a>=2?[I]:[]),...(b>=2?[S]:[]),...x.map(m=>mul(C,m)),...y.map(m=>mul(E,m))];o.set(key(F),F);}}}
  }const outs=[...o.values()];memo.set(mk,outs);return outs;
 }
 const total=new Map;const add=F=>{total.set(key(F),F);};let passed=0;
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 if(!ok(a,b,flag(f,e),flag(f,e))||!ok(b,a,flag(c,d),flag(c,d)))continue;if(a===0&&b===0)continue;
 const h=(a>=2)+(b>=2),lo=W(a)+W(b),i=enc(c,d,flag(b,a),flag(e,f)),j=enc(e,f,flag(d,c),flag(a,b));const [C,E]=roots(1);
 for(let g=0;2*g+h<=maxF;g++){const h2=(maxF-h)/2-g;if(!Number.isInteger(h2))continue;
 for(let p1=D[i][g];2*(p1+D[j][h2])+lo<=deficitLimit;p1++)for(let p2=D[j][h2];2*(p1+p2)+lo<=deficitLimit;p2++){
 for(const x of rec(i,g,p1,-1))for(const y of rec(j,h2,p2,-1)){const v=[...x.map(m=>mul(C,m)),...y.map(m=>mul(E,m))],F=[...(a>=2?[I]:[]),...(b>=2?[S]:[]),...v,...v.map(m=>canon([m[0],-m[1],-m[2],m[3]]))];add(F);}
 }}}
 for(let a=0;a<4;a++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 if(!ok(a,a,flag(c,d),flag(e,f)))continue;const h=2*(a>=2),lo=2*W(a),i=enc(c,d,flag(a,a),flag(d,c)),j=enc(e,f,flag(a,a),flag(f,e));
 for(let g=0;2*g+h<=maxF;g++){let h2=(maxF-h)/2-g;if(!Number.isInteger(h2)||h2<0)continue;
 for(let p1=D[i][g];2*(p1+D[j][h2])+lo<=deficitLimit;p1++)for(let p2=D[j][h2];2*(p1+p2)+lo<=deficitLimit;p2++){
 const [C]=roots(1),[E]=roots(-1);for(const x of rec(i,g,p1,-1))for(const y of rec(j,h2,p2,1)){
 const small=[...x.map(m=>mul(C,m)),...y.map(m=>mul(E,m))],F=[...(a>=2?[I,S]:[]),...small,...small.map(rho)];add(F);}
 }}}
 return [...total.values()];
}

module.exports={bandTable,negativeBand};
if(require.main===module){
const counts=[8,4,32,10,126,42,544,152,2302,674];
const all=new Map;
const ordinary=bandTable(25,true);
console.log(JSON.stringify({ordinary:ordinary.min,reflected:ordinary.sym}));
for(let n=16;n<=25;n++){
  const shapes=negativeBand(n);
  if(shapes.length!==counts[n-16]||shapes.some(A=>inverseCandidates(A).count.all))
    throw Error('entire superlevel contour at '+n);
  all.set(n,shapes);
  console.log(JSON.stringify({size:n,negative:shapes.length,fullInverseSurvivors:0}));
}
const neutralSix=negativeBand(6,0),neutralEight=negativeBand(8,0);
if(neutralSix.length!==2||neutralEight.length!==2)throw Error('neutral superlevel contours');
for(const [n,k] of [[16,6],[17,6],[18,6],[19,6],[16,8],[17,8],[24,1]]){
  const sets=k===1?negativeBand(24,-3):all.get(n);
  const minor=k===1?[[[1,0,0,1]]]:k===6?neutralSix:neutralEight;
  let missed=0,compatible=0;
  for(const A of sets){
    const x=inversePartial(A,n-k);
    if(x.unresolved>=n-k)throw Error('reference coverage');
    for(const J of x.missed){
      missed++;
      if(minor.some(Y=>traceEmbed(J.map(j=>A[j]),Y)))compatible++;
    }
  }
  if(compatible)throw Error('partial superlevel inverse');
  console.log(JSON.stringify({major:n,minor:k,candidates:sets.length,missedSubsets:missed,compatible}));
}
}
