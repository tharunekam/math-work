'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const {firstZeroFormula}=require('../first-zero-lrat/search.cjs');
function cornerFormula(known=[],target=[8,25,30,47,54,63,76,92,93,106,115,131]) {
  const f=firstZeroFormula(1,true),types=new Set(['red','blue','prefix-up','increment','prefix-down','predecessor','window','true','false','at-most-twelve']);
  const rows=f.rows.filter((_,i)=>types.has(f.types[i]));rows.push([140+138*13+12-1]);
  rows.push(Array.from({length:9},(_,j)=>j+1));rows.push(Array.from({length:8},(_,j)=>132+j));
  if(known.length){const [left,right]=known;for(let j=0;j<left;j++)rows.push([-j-1]);rows.push([left+1]);if(known.length>=2){rows.push([right+1]);for(let j=right+1;j<139;j++)rows.push([-j-1])}}
  rows.push(target.map(i=>-i-1));return rows
}
if(require.main===module){const dir=process.argv[2],rows=cornerFormula(),raw='p cnf 1951 '+rows.length+'\n'+rows.map(c=>c.join(' ')+' 0').join('\n')+'\n',sha256=crypto.createHash('sha256').update(raw).digest('hex');if(sha256!=='ecd8c50ccb2af2578fc624973297e00fef942cf32e2da19acc799685cba4ef86')throw Error('incorrect physical rows');fs.mkdirSync(dir,{recursive:true});fs.writeFileSync(path.join(dir,'input.cnf'),raw);fs.writeFileSync(path.join(dir,'input.json'),JSON.stringify({label:'corner139',variables:1951,rows:rows.length,sha256})+'\n')}
module.exports={cornerFormula};
