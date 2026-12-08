'use strict';
const Z=require('./high-symbolic.js'),{realField}=require('./high-real-sections.js');
const {finiteFieldOfSteps}=require('../six-higher-model-three-number-field.js');
const {primitiveZ,divZ}=require('../six-higher-model-nine-projection.js');
const trim=p=>{while(p.length&&!p.at(-1).length)p.pop();return p;};
const plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>Z.add(a[i]||[],b[i]||[]))),minus=(a,b)=>plus(a,b.map(Z.neg));
const prod=(a,b)=>{const p=[];for(const [i,x]of a.entries())for(const [j,y]of b.entries())p[i+j]=Z.add(p[i+j]||[],Z.mul(x,y));return trim(p);};
const scale=(a,k)=>a.map(p=>Z.scale(p,k));
function lineChart(i,root,line){
 const R=realField(root),l=line.map(p=>p.map(BigInt)),K=Z.charts()[i].K,pivot=R.zero(l[1])?2:1,other=3-pivot,d=l[pivot];
 const E=K.map(e=>trim([Z.sub(Z.mul(d,e[0]),Z.mul(e[pivot],l[0])),Z.sub(Z.mul(d,e[other]),Z.mul(e[pivot],l[other]))]));
 return {R,d,E,pivot};
}
function geometry(E,d,w){const X=minus(E[w[0]],E[w[1]]),N=scale(prod([d],minus(plus(E[w[0]],E[w[1]]),[Z.scale(d,2)])),8);
 const xx=prod(X,X);return [xx,minus(N,xx),N].map(v=>E.map(h=>minus(v,scale(prod([d],h),4))));}
function oneLine(i,root,row,free){
 const {d,E,pivot}=lineChart(i,root,row.l),all=[...free,...row.w],outerPairs=new Set(all.map(w=>w.slice(0,2).join()));
 if(outerPairs.size!==3||all.length!==3)throw Error('line needs a different multiplicity bound');
 // Nine points in three sign orbits require at least two orbits to contain three.
 const h=primitiveZ(root.p.map(BigInt)),a=h.at(-1),e=h.length-1,F=h.map((v,j)=>j===e?1n:v*a**BigInt(e-1-j)),G=all.map(w=>geometry(E,d,w));
 function run(f){try{
  const N=finiteFieldOfSteps(f,a),C=G.map(rows=>rows.map(eq=>eq.map(N.cast))),out=[];
  for(let j=0;j<3;j++)for(let k=0;k<j;k++){
   const tests=[...C[j],...C[k]].filter(g=>g.every(v=>v.length)).map(g=>g.filter(x=>x.length>1)).sort((a,b)=>a.length-b.length);
   if(!tests.length){out.push({pair:[k,j],wild:true});continue;}
   const sols=new Map();for(const seed of tests[0]){let support=N.sqfree(seed);
    for(const g of tests.slice(1)){let missed=support;for(const q of g){const c=N.gcd(missed,q);if(c.length>1)missed=N.div(missed,c);if(missed.length<2)break;}
     if(missed.length>1)support=N.div(support,missed);if(support.length<2)break;}
    if(support.length>1){const p=support.map(t=>t.map(String));sols.set(JSON.stringify(p),p);}}
   if(sols.size)out.push({pair:[k,j],polys:[...sols.values()]});
  }
  return [{f:f.map(String),out}];
 }catch(err){if(!err.factor)throw err;const g=err.factor,j=divZ(f,g);if(!j||g.length<2||j.length<2)throw err;return [...run(g),...run(j)];}}
 return {pivot,a:String(a),pieces:run(F)};
}
function chart(i,steps,grades){const rows=[];for(const v of grades.lines)for(const [k,line]of v.lines.entries()){
 const r=oneLine(i,steps.roots[v.j],line,v.free);rows.push({j:v.j,k,...r});}return {i,rows};}
module.exports={lineChart,geometry,oneLine,chart};