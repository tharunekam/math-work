/** Verify fixed 90-site four-term-progression-free equality fibres.
 * node run.mjs regression
 * node run.mjs full 22 0 4096    # half weight, start inclusive and stop exclusive
 * node run.mjs full 23
 * node run.mjs near 21 29755708651703 4
 */
import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {unpackZDD} from '../zdd.mjs';
import {physicalUpper23} from '../mixed-seed-cover/audit.mjs';
import {higherPhysical} from './higher.mjs';
import {prepareEquality} from './equal.mjs';
import {runFibres} from './batch.mjs';

const here=dirname(fileURLToPath(import.meta.url)),base=dirname(here);
const args=process.argv.slice(2),mode=args[0]||'regression';
const hash=b=>createHash('sha256').update(b).digest('hex'),readJson=p=>JSON.parse(readFileSync(p,'utf8'));
const mf=readJson(join(base,'manifest.json'));
const packed=Buffer.concat(mf.parts.map(p=>{const raw=readFileSync(join(base,p.file));if(raw.length!==p.bytes||hash(raw)!==p.sha256)throw Error(p.file);return raw;}));
const tree=unpackZDD(mf,k=>{const l=mf.levels[k],raw=packed.subarray(l.offset,l.offset+l.bytes);if(hash(raw)!==l.sha256)throw Error('physical layer');return raw;});
const cap=physicalUpper23();if(hash(cap)!=='511ce8dcfb0d3f8dddde86a7bafcba41d5185943ff7c9fc67d1538a937e3a110')throw Error('width capacity table');
const first=new Float64Array(8281508);let at=0;
function visit(id,w){if(!id)return;if(id===1){first[at++]=w;return;}visit(tree.low[id],w);visit(tree.high[id],w+2**tree.level[id]);}
visit(tree.low.length-1,0);if(at!==first.length)throw Error('physical weight-21 count');
const words={21:first},next=k=>words[k]||(words[k]=higherPhysical(next(k-1))),evalFibre=prepareEquality();
function bits(w){let k=0;for(let l=w|0;l;l&=l-1)k++;for(let h=Math.floor(w/2**32);h;h&=h-1)k++;return k;}
function distance(a,b){return bits(((a|0)^(b|0))>>>0)+bits(Math.floor(a/2**32)^Math.floor(b/2**32));}
function pairsHash(rows){const raw=Buffer.alloc(rows.length*12);let o=0;for(const row of rows)for(const w of row){raw.writeUIntLE(w,o,6);o+=6;}return hash(raw);}
function run(k,accept){const r=runFibres(next(k),40-k,accept,cap,evalFibre);
 return {...r,pairs_sha256:pairsHash(r.pairs)};}
if(mode==='full'){
 const k=Number(args[1]||23);if(![21,22,23,24].includes(k))throw Error('weight');
 const lo=Number(args[2]||0),hi=Number(args[3]||next(k).length);
 if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||hi>next(k).length||lo>=hi)throw Error('range');
 console.log(JSON.stringify({lo,hi,...run(k,(_,i)=>i>=lo&&i<hi)}));
}else if(mode==='near'){
 const k=Number(args[1]),center=Number(args[2]),radius=Number(args[3]);
 if(![21,22,23,24].includes(k)||bits(center)!==k||!Number.isInteger(radius)||radius<0)throw Error('near domain');
 console.log(JSON.stringify({center,radius,...run(k,w=>distance(w,center)<=2*radius)}));
}else if(mode==='regression'){
 const reference=readJson(join(here,'regression.json'));
 for(const task of reference.fibres){const r=evalFibre(task.left,task.weight,cap);if(JSON.stringify(r.right)!==JSON.stringify(task.right))throw Error('sharp left');}
 for(const t of reference.checks){
  const result=t.kind==='all'?run(t.k,()=>true):t.kind==='stride'?run(t.k,(_,i)=>i%t.stride===0):
   run(t.k,w=>distance(w,t.center)<=2*t.radius);
  if(result.checked!==t.checked||result.nonempty!==t.nonempty||result.pairs_sha256!==t.pairs_sha256||result.pairs.length!==t.boards)throw Error(t.name);
  console.log(JSON.stringify({case:t.name,checked:result.checked,boards:result.pairs.length,sha256:result.pairs_sha256}));
 }
}else throw Error('unknown mode');
