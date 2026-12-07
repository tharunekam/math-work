'use strict';
const {denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
const powers=require('./opposite-power-census-50-inventory.json'),summary=require('./opposite-terminal-splits-50-summary.json');
function exactGapCandidates(){
 const cap=new Map();for(const [n,k,D]of summary.checks){if(cap.has(n)&&cap.get(n)!==D)throw Error('different proposed diameters');cap.set(n,D);}
 const tab=new Map([...cap].map(([n])=>[n,new Uint8Array(1+Math.floor(n/2)).fill(255)]));
 denseCongruenceClasses(Math.ceil(Math.max(...cap.values())/2),Math.min(...cap.keys()),0,2**20,null,(n,s,a,b,c,d,len)=>{
  if(len>cap.get(n))return;let e=Math.abs((b*c-a*d)%n);e=Math.min(e,n-e);const t=tab.get(n);if(len<t[e])t[e]=len;
 },{acceptLevel:n=>tab.has(n),translationsOnly:true});
 const rows=[];for(const [n,D]of [...cap].sort((a,b)=>a[0]-b[0])){const m=tab.get(n),splits=[D-2,D-1].filter(k=>Math.min(k,m[k])<D&&Math.min(k+2,m[k])===D),p=new Map(powers.powers.find(z=>z[0]===n)[1]),gaps=[];
  for(let i=0;i<splits.length;i++)for(let j=i;j<splits.length;j++){let e=(splits[i]+splits[j])%n;e=Math.min(e,n-e);gaps.push([splits[i],splits[j],Math.min(51,e,p.get(e)??Infinity)]);}
  rows.push({n,D,splits,gaps});
 }return {cappedAt:51,rows};
}
function verify(){
 const g=exactGapCandidates(),short=g.rows.filter(v=>v.gaps.some(x=>x[2]<50));
 if(short.length!==2||short[0].n!==1511||short[0].D!==51||short[1].n!==1805||short[1].D!==52)throw Error('short gaps');
 const p=require('./prime-phase-row-complete-1511.json'),a=require('./complete-original-signed-spectrum-1805.json'),b=require('./complete-original-signed-spectrum-1822.json');
 if(p.signed.length-1!==52||a.signed.length-1!==52||b.signed.length-1!==53||a.translation_distances[51]!==51||a.rotated_translation_distances[51]+1!==52||a.translation_distances[102]!==49||b.translation_distances[51]!==51||b.rotated_translation_distances[51]+1!==53||b.translation_distances[102]!==50||b.signed[53]!==20||b.signed[52]!==348)throw Error('attainment');
 const x=require('./split-candidate-torus-1653-1676.json').find(r=>r.n===1653),y=require('./split-candidate-torus-1822-1957.json').find(r=>r.n===1886);
 if(x.cap!==52||!x.rows.some(([u,t])=>u===115&&t===null)||y.cap!==53||!y.rows.some(([u,t])=>u===737&&t===null))throw Error('torus witness');
 const others=summary.checks.filter(r=>r[0]!==1822);if(others.some(r=>r[5]<348)||others.filter(r=>r[0]!==1653&&r[0]!==1886).some(r=>r[4]<20))throw Error('population minima');
 return {gapCandidates:g,onlyGap49:1805,minimumTerminal:20,minimumPreceding:348,attainedAt:1822};
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify,exactGapCandidates};
