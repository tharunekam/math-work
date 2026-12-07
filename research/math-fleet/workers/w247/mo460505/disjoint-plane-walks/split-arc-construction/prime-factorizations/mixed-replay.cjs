// Replay the complete mixed-block search on a compact list of factorization actions.
const fs=require('node:fs'),path=require('node:path');
const {isoms,factorTables}=require('./factorizations.cjs');
const {makeFrames}=require('./relative-markings.cjs');
const {signedCover}=require('./mixed-cover.cjs');
const {prepareFactorization,pencilOrbits}=require('../order-three-factorizations/pencil-orbits.cjs');
const source=process.argv[2],mode=process.argv[3]??'census',lo=Number(process.argv[4]??0),hi=Number(process.argv[5]??1e9);
const raw=JSON.parse(fs.readFileSync(source,'utf8')),list=(raw.models??raw).filter(m=>m.generator||m.classes?.length);
const input=list.map(m=>({table:factorTables(m.factors),classes:m.classes??[{generator:m.generator}]}));
const literal=fs.readFileSync(path.join(__dirname,'../../local-lines.mjs'),'utf8').match(/const designs=(.*)/)[1];
const frames=makeFrames(input,JSON.parse(literal),isoms);
if(mode==='census')fs.writeSync(1,'id,candidates,visits,cutoffs,solutions\n');
for(const m of frames){const p=prepareFactorization(m.factors);
 if(mode==='frames'){
   fs.writeSync(1,m.model+' '+m.sections.length+'\n'+m.factors.map(row=>row.flat().join(' ')).join('\n')+'\n'+m.sections.map(([k,l])=>[k,...l].join(' ')).join('\n')+'\n');continue;
 }
 for(let i=0;i<m.sections.length;i++){
  const id=10000*m.model+i;if(id<lo||id>hi)continue;const {orbits,representatives}=pencilOrbits(p,m.sections[i][1]);
  if(mode==='orbits'){fs.writeSync(1,id+' '+orbits.length+'\n'+orbits.map(o=>o.flat().join(' ')).join('\n')+'\n');continue;}
  if(mode!=='census')throw Error('unknown mode');
  const r=signedCover(orbits,representatives,3000000);
  fs.writeSync(1,[id,r.n,r.visits,Number(r.cut),r.solutions.length].join(',')+'\n');
  if(r.solutions.length)for(const picked of r.solutions)console.error(JSON.stringify({id,section:m.sections[i],factors:m.factors,pencils:picked.flatMap(j=>orbits[j])}));
 }
}
