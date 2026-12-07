import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {assemble} from './assemble.mjs';

const [input,output]=process.argv.slice(2);
if(!output)throw Error('usage: node assemble-local.mjs TRACE_DIRECTORY OUTPUT');
const parts=Array.from({length:64},(_,i)=>{
  const stem=join(input,String(i*65536).padStart(7,'0'));
  return {...JSON.parse(readFileSync(stem+'.json')),bytes:readFileSync(stem+'.uint64le')};
});
const result=assemble(parts,bytes=>createHash('sha256').update(bytes).digest('hex'));
mkdirSync(output,{recursive:true});
writeFileSync(join(output,'opposed-21-20.uint64le'),result.bytes);
writeFileSync(join(output,'summary.json'),JSON.stringify(result.summary,null,2)+'\n');
writeFileSync(join(output,'minimal.tsv'),result.minimal.map(row=>row.join('\t')).join('\n')+'\n');
writeFileSync(join(output,'menus.tsv'),[...result.menus.keys()].sort((a,b)=>a-b)
  .map(m=>[m,...result.menus.get(m)].join('\t')).join('\n')+'\n');
console.log(JSON.stringify(result.summary));
