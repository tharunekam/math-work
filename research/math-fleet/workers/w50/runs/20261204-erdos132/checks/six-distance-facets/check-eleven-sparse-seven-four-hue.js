'use strict';
const {anchoredStarTables,elevenCensus}=require('./check-uncapped-eleven-sparse-seven.js');
// Low-frequency eight-site words reuse the exact signed SevenAnchorPairs registry.
// High-frequency eight-site words use only FOUR-hue subconfiguration catalogues.
function run(bank,details=false){
 const form=(n,words)=>({n,patterns:words.map(w=>[...w].map(Number))});
 const old=bank.seven.map(v=>v.word);
 const roots=anchoredStarTables(form(5,bank.five),form(6,bank.six),form(7,old),4);
 let heavy=0,light=0;
 for(const [i,r]of roots.entries()){
  const original=bank.seven[i].one.map(s=>Number(s.slice(0,-1)));
  const base=[0,0,0,0,0];for(const a of r.word)base[Number(a)]++;
  function isHeavy(s){const f=base.slice();for(let k=0;k<7;k++,s=Math.floor(s/5))f[s%5]++;return f.some(c=>c>13);}
  if(original.some(isHeavy))throw Error('unexpected heavy entry in signed light registry');
  const exceptional=r.hits.filter(isHeavy);
  heavy+=exceptional.length;light+=original.length;
  r.hits=[...new Set([...original,...exceptional])].sort((a,b)=>a-b);
 }
 const proof=elevenCensus(bank,roots,details);
 const levels=proof.counts[0].map((_,i)=>Object.fromEntries(['generated','frequency','blocked','kept'].map(k=>[k,proof.counts.reduce((a,z)=>a+z[i][k],0)])));
 if(levels[0].kept!==237||levels[3].frequency!==91||proof.results.length)throw Error('unaccounted eleven-site word');
 return {light,heavy,levels,...details?{roots,proof}:{}};
}
module.exports=run;
if(require.main===module){const fs=require('node:fs'),path=require('node:path');
 const bank=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-anchor-word-banks.json'),'utf8'));console.log(JSON.stringify(run(bank,process.argv.includes('--full'))));}
