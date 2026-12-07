import {readFileSync,mkdirSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {buildIndex,scan} from './frontier.mjs';

const [low,high,output]=process.argv.slice(2);
if (!output) throw Error('usage: node run.mjs LOW HIGH OUTPUT_DIRECTORY');
const directory=new URL('../../../population21/',import.meta.url);
const manifest=JSON.parse(readFileSync(new URL('manifest.json',directory)));
const hash=bytes=>createHash('sha256').update(bytes).digest('hex');
const index=buildIndex(manifest,part=>{
  const bytes=readFileSync(new URL(part.name,directory));
  if (hash(bytes)!==part.sha256) throw Error('census hash: '+part.name);
  return bytes;
});
mkdirSync(output,{recursive:true});
for (let first=Number(low);first<Number(high);first+=65536) {
  const result=scan(index,first,Math.min(Number(high),first+65536));
  result.stats.canonical_sha256=hash(result.bytes);
  writeFileSync(join(output,first+'.uint64le'),result.bytes);
  writeFileSync(join(output,first+'.json'),JSON.stringify({stats:result.stats,minimal:result.minimal})+'\n');
  console.log(JSON.stringify(result.stats));
}
