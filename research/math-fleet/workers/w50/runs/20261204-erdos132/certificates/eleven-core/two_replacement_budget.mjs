import {readFileSync} from 'node:fs';

// Each new point replaces one old site and introduces at most one edge to the
// other new point. The check bounds each colour independently, for all choices
// of two old sites including repeated choices.
const words = readFileSync(new URL('../models.tsv', import.meta.url), 'utf8').trim().split('\n')
  .map(line=>line.split(' ')).filter(([,kind,n])=>kind==='K' && n==='9').map(row=>row[3]);
if (words.length!==4) throw new Error('Expected the four checked models');
const colours=[0,1,2,3], sites=Array.from({length:9},(_,v)=>v);
const models=words.map(word=>{
  const degree=sites.map(()=>[0,0,0,0]), frequency=[0,0,0,0];
  let index=0;
  for (let i=0;i<9;i++) for (let j=i+1;j<9;j++) {
    const colour=Number(word[index++]);
    frequency[colour]++;
    degree[i][colour]++;
    degree[j][colour]++;
  }
  return {frequency,degree};
});
const spokeLimit={};
for (const {frequency,degree} of models) for (const row of degree) for (const c of colours) {
  const old=frequency[c]-row[c];
  spokeLimit[old]=Math.max(spokeLimit[old]??0,row[c]);
}
const surviving=[];
const checked=[];
for (const [model,{frequency,degree}] of models.entries()) for (const a of sites) for (const b of sites) {
  const bound=colours.map(c=>frequency[c]+spokeLimit[frequency[c]-degree[a][c]]+
    spokeLimit[frequency[c]-degree[b][c]]+1);
  if (bound.every(x=>x>=12)) {
    if (!degree.every(row=>row.every(d=>d===2))) throw new Error('Surviving nonregular card');
    surviving.push([model,a,b]);
  }
  checked.push({model,a,b,bound});
}
console.log(JSON.stringify({spokeLimit,checked:checked.length,surviving:surviving.length,
  survivingModels:[...new Set(surviving.map(row=>row[0]))]},null,2));
