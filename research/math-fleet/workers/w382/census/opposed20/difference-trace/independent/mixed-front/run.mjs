/** Replay one fixed population chunk or any contiguous interval within it. */
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {cap23,prepareMixed,scanMixed,tailRouter} from './mixed.mjs';

const [population,footprint,output,chunkValue,firstValue,lastValue]=process.argv.slice(2);
if(!chunkValue)throw Error('usage: node run.mjs POPULATION_DIRECTORY FOOTPRINT_DIRECTORY OUTPUT CHUNK [FIRST STOP]');
const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
const manifestBytes=readFileSync(join(population,'manifest.json'));
if(digest(manifestBytes)!=='e78710d46a44fd1cd29495a95c39419d9f8f09fe63b6fd8927ce9be0091c9901')throw Error('left manifest');
const mf=JSON.parse(manifestBytes),idx=Number(chunkValue),part=mf.chunks[idx],bytes=readFileSync(join(population,part.name));
if(digest(bytes)!==part.sha256)throw Error('immutable left words');
const pack=Buffer.from(readFileSync(join(footprint,'decision.b64'),'ascii').trim(),'base64');
if(digest(pack)!=='51068771971973fc4beb3338e8c6f1a8164d182afaba2af173a069227bccca81')throw Error('right footprint package');
const {decodeFootprint}=await import(pathToFileURL(resolve(footprint,'codec.mjs')).href);
const f=prepareMixed(decodeFootprint(pack)),cap=cap23(),router=tailRouter(cap);
const first=firstValue===undefined?part.first:Number(firstValue),stop=lastValue===undefined?part.stop:Number(lastValue);
if(!(part.first<=first&&first<stop&&stop<=part.stop))throw Error('range outside census chunk');
const r=scanMixed(bytes,part,f,cap,first,stop,router),prefix=String(first).padStart(7,'0');
const phys=r.counts;
if(router.counts.free_boards||router.counts.opposed!==router.physical.length)throw Error('terminal accounting');
const sorted=router.physical.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
const trace=Buffer.alloc(sorted.length*16);
for(let i=0;i<sorted.length;i++){const [l,v]=sorted[i];if(i&&l===sorted[i-1][0]&&v===sorted[i-1][1])throw Error('duplicate terminal row');
  trace.writeBigUInt64LE(BigInt(l),16*i);trace.writeBigUInt64LE(BigInt(v),16*i+8);}
const receipt={...phys,tail_router:router.counts,eligible_near_bitmap_sha256:digest(r.nearBitmap),
  split_survivor_bitmap_sha256:digest(r.survivorBitmap),opposed_trace_sha256:digest(trace)};
mkdirSync(output,{recursive:true});
writeFileSync(join(output,prefix+'.eligible'),r.nearBitmap);
writeFileSync(join(output,prefix+'.surviving'),r.survivorBitmap);
writeFileSync(join(output,prefix+'.opposed.uint64le'),trace);
writeFileSync(join(output,prefix+'.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt));
