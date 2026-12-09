// node triangle-overlay.js triangle-star.json ../lts-w32-20261209t184940z/nonparallel-reflections.json
function overlay(input,prev){
 const orbit=z=>{let [x,y]=z.map(BigInt);return [[x,y],[-y,x],[-x,-y],[y,-x]];},canon=z=>orbit(z).find(([x,y])=>x>0n&&y>=0n).map(String),key=z=>z.join(","),norm=z=>z.reduce((s,x)=>s+BigInt(x)**2n,0n),count=input.count;
 function fill(required,old,E,shift){let m=new Map();for(let z of required){let p=canon(z);m.set(key(p),{z:p,E,r:String(norm(p))});}for(let i=0;i<old.length&&m.size<count;i++){let a=old[(i+shift)%old.length];if(!m.has(key(a.z)))m.set(key(a.z),a);}if(m.size!==count)throw Error("fill");return [...m.values()];}
 function palette(A){let B=A.map(c=>c.flatMap((arr,t)=>arr.flatMap(a=>orbit(a.z).map(z=>({z,t}))))),D=new Set(),D0=new Set();if(new Set(B.flat().map(a=>key(a.z))).size!==512)throw Error("duplicate");for(let a of B[0])for(let b of B[1]){let d=(a.z[0]-b.z[0])**2n+(a.z[1]-b.z[1])**2n;D.add(d);if(a.t===0&&b.t===0)D0.add(d);}return {K:D.size,pairK:D0.size};}
 let out=[],tests=0;
 for(let [name,base] of [["original",input.baseline],["nonparallel",prev.best.A]])for(let r of input.results){let c=r.c,pinE=c===0?[1,5]:[2,6],tarE=c===0?[2,6]:[1,5],best=null;for(let mask=1;mask<1<<r.witness.length;mask++){let witness=r.witness.filter((_,i)=>(mask>>i)&1);for(let shift of [0,4,8,12]){let A=base.map((arr,i)=>arr.map((t,j)=>j!==0?t:i===c?fill(r.pins,t,pinE,shift):fill(witness.flat(),t,tarE,shift)));let s=palette(A);tests++;if(!best||s.K<best.stats.K)best={name,c,mask,shift,A,stats:s,pins:r.pins,witness};}}out.push({control:palette(base),best});}
 return {tests,out};
}
console.log(JSON.stringify(overlay(...process.argv.slice(2).map(p=>JSON.parse(require('fs').readFileSync(p,'utf8')))),null,2));
