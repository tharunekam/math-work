/** Replay the twelve maximal physical seed packets and their verified downward classifications.
 * node run.mjs /path/to/pinned/worker/native/portable21/footprint20
 */
import {readFileSync} from 'node:fs';
import {resolve,join,dirname} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {unpackZDD} from '../../zdd.mjs';
import {physicalUpper23,physicalCuts,physicalAudit} from '../audit.mjs';
import {verifySelected} from './verify.mjs';
const here=dirname(fileURLToPath(import.meta.url)),cover=dirname(here),zdd=dirname(cover);
const worker=process.argv[2];if(!worker)throw Error('supply worker footprint20 directory at f271175cccbfc994c330135a8d98bbb88d94a15b');
const hash=b=>createHash('sha256').update(b).digest('hex'),json=p=>JSON.parse(readFileSync(p,'utf8'));
const mf=json(join(zdd,'manifest.json'));
const bytes=Buffer.concat(mf.parts.map(r=>{const b=readFileSync(join(zdd,r.file));if(b.length!==r.bytes||hash(b)!==r.sha256)throw Error(r.file);return b;}));
const tree=unpackZDD(mf,k=>{const r=mf.levels[k],b=bytes.subarray(r.offset,r.offset+r.bytes);if(hash(b)!==r.sha256)throw Error('ZDD layer');return b;});
const {decodeFootprint}=await import(pathToFileURL(resolve(worker,'codec.mjs')));
const f=Buffer.from(readFileSync(resolve(worker,'decision.b64'),'utf8').trim(),'base64');
if(hash(f)!=='51068771971973fc4beb3338e8c6f1a8164d182afaba2af173a069227bccca81')throw Error('positive masks');
const rawBank=Buffer.from(readFileSync(join(zdd,'..','first-cut-33840','words.b64'),'utf8').trim(),'base64');
if(hash(rawBank)!=='68740a7ef29147f93a467caa613a878ec74b00d7d058a89bc7b97f03b303a481')throw Error('survivor bank');
let last=0,delta=0,mult=1;const bank=[];for(const b of rawBank){delta+=(b&127)*mult;if(b&128){mult*=128;continue;}bank.push(last+=delta);delta=0;mult=1;}
const plans=json(join(cover,'complete.json')),bases=[];
const verifier=physicalAudit(tree,bank,{counts:{},excludes:()=>true},(w,lo,hi)=>{if(hi-lo===127)bases.push(w);if(hi-lo>127)throw Error('a larger group exists');});
for(const packet of plans.packets){const stem=join(cover,'output',String(packet[0]).padStart(7,'0')),row=json(stem+'.json');
 const b=Buffer.from(readFileSync(stem+'.b64','utf8').trim(),'base64');if(hash(b)!==packet[4]||hash(b)!==row.sha256)throw Error('plan hash');verifier.range(b,row);}
const result=json(join(here,'minima.json')),audit=json(join(here,'audit.json'));
if(JSON.stringify(bases.sort((a,b)=>a-b))!==JSON.stringify(result.results.map(r=>r.base).sort((a,b)=>a-b)))throw Error('maximum seed sources differ');
const cap=physicalUpper23();if(hash(cap)!=='511ce8dcfb0d3f8dddde86a7bafcba41d5185943ff7c9fc67d1538a937e3a110')throw Error('physical capacities');
const got=verifySelected(result,tree,decodeFootprint(f).yes.map(r=>r[0]),cap,physicalCuts,bank);
if(JSON.stringify(got)!==JSON.stringify(audit))throw Error('independent local reduction result mismatch');
console.log(JSON.stringify({...got,obstructions:got.obstructions.length}));
