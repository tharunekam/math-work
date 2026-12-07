/** Rebuild the minimal family of shared W382 left seeds; verify every strict inclusion. */
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {dirname,resolve,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {unpackZDD} from '../../zdd.mjs';
import {originalSeeds,reduceSeeds} from './source.mjs';
import {minimalDiagram} from './minimal.mjs';
import {verifyMinimal} from './verify.mjs';

const here=dirname(fileURLToPath(import.meta.url)),cover=dirname(here),zdd=dirname(cover);
const out=resolve(process.argv[2]||join(here,'replay')),digest=b=>createHash('sha256').update(b).digest('hex');
const readJson=p=>JSON.parse(readFileSync(p,'utf8'));
const source=readJson(join(zdd,'manifest.json')),plans=readJson(join(cover,'complete.json'));
const data=Buffer.concat(source.parts.map(p=>{const bytes=readFileSync(join(zdd,p.file));
  if(digest(bytes)!==p.sha256||bytes.length!==p.bytes)throw Error(p.file);return bytes;}));
const tree=unpackZDD(source,i=>{const l=source.levels[i],part=data.subarray(l.offset,l.offset+l.bytes);
  if(digest(part)!==l.sha256)throw Error('layer');return part;});
const rows=plans.packets.map(([a])=>readJson(join(cover,'output',String(a).padStart(7,'0')+'.json')));
const physical=originalSeeds(tree,j=>{const r=rows[j],b=Buffer.from(readFileSync(join(cover,'output',String(r.lo).padStart(7,'0')+'.b64'),'utf8').trim(),'base64');
  if(digest(b)!==plans.packets[j][4]||digest(b)!==r.sha256)throw Error('packet '+j);return b;},rows);
if(physical.seeds.length!==2355942)throw Error('seed count');
const family=minimalDiagram(physical.seeds),words=family.words();
function put(raw,x){while(x>=128){raw.push(128+x%128);x=Math.floor(x/128);}raw.push(x);}
let prior=0;const table=[];for(const w of words){put(table,w-prior);prior=w;}
const encoded=Buffer.from(table);mkdirSync(out,{recursive:true});writeFileSync(join(out,'minimum.uleb128'),encoded);
const result=verifyMinimal(physical.seeds,physical.sizes,words,r=>console.log(JSON.stringify(r))),links=[];
prior=0;for(let i=0;i<result.parent.length;i++){const j=result.parent[i]-1;if(j===i)continue;
  if(j<0||j>=i)throw Error('invalid parent');put(links,i-prior);put(links,i-j);prior=i;}
const flat=Buffer.from(links);
writeFileSync(join(out,'implications.uleb128'),flat);
const summary={original:physical.seeds.length,minimum:words.length,minimum_sha256:digest(encoded),
  implication_bytes:flat.length,implication_sha256:digest(flat),distances:result.distances,
  maximum:result.maximum,physical_domain:result.words,verification:result.evidence};
writeFileSync(join(out,'verified.json'),JSON.stringify(summary,null,2)+'\n');
if(process.argv.includes('--two-deletions')){
  const two=reduceSeeds(physical.seeds,physical.sizes,2);
  writeFileSync(join(out,'two-deletions.json'),JSON.stringify({retained:two.retained,by_weight:two.stats},null,2)+'\n');
}
console.log(JSON.stringify(summary));
