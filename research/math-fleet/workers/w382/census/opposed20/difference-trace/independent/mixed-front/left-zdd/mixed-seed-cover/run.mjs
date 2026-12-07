/** Reproduce or independently verify any contiguous span of the mixed-routing forest.
 * node run.mjs audit /path/to/pinned/worker/native/portable21/footprint20 0 127
 * node run.mjs produce /path/to/pinned/worker/native/portable21/footprint20 0 1 /tmp/plans
 * Worker footprint input: f271175cccbfc994c330135a8d98bbb88d94a15b.
 */
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {resolve,join,dirname} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {unpackZDD} from '../zdd.mjs';
import {prepareMixed} from '../../mixed.mjs';
import {coverRouter} from './forest.mjs';
import {physicalUpper23,physicalCuts,physicalAudit} from './audit.mjs';

const here=dirname(fileURLToPath(import.meta.url)),zdd=dirname(here);
const [mode,worker,begin='0',stop='127',specifiedTarget]=process.argv.slice(2);
const target=specifiedTarget || (mode==='partitions'?join(here,'partition-choice','output'):
  (mode?.startsWith('hybrid')?join(here,'hybrid','output'):join(here,'output')));
const first=Number(begin),last=Number(stop);
if(!['audit','produce','hybrid','hybrid-audit','partitions'].includes(mode)||!worker||!Number.isInteger(first)||!Number.isInteger(last)||
    first<0||first>=last||last>127)throw Error('mode, pinned footprint20 directory and range 0..127 required');
const hash=bytes=>createHash('sha256').update(bytes).digest('hex');
const json=path=>JSON.parse(readFileSync(path,'utf8'));
const manifest=json(join(zdd,'manifest.json'));
const packed=Buffer.concat(manifest.parts.map(p=>{const raw=readFileSync(join(zdd,p.file));
  if(raw.length!==p.bytes||hash(raw)!==p.sha256)throw Error(p.file);return raw;}));
const tree=unpackZDD(manifest,i=>{const row=manifest.levels[i];const b=packed.subarray(row.offset,row.offset+row.bytes);
  if(hash(b)!==row.sha256)throw Error('ZDD layer '+i);return b;});
const {decodeFootprint}=await import(pathToFileURL(resolve(worker,'codec.mjs')));
const physicalSource=Buffer.from(readFileSync(resolve(worker,'decision.b64'),'utf8').trim(),'base64');
if(hash(physicalSource)!=='51068771971973fc4beb3338e8c6f1a8164d182afaba2af173a069227bccca81')throw Error('positive footprint source');
const footprint=decodeFootprint(physicalSource);
const rawWords=Buffer.from(readFileSync(join(zdd,'..','first-cut-33840','words.b64'),'utf8').trim(),'base64');
if(hash(rawWords)!=='68740a7ef29147f93a467caa613a878ec74b00d7d058a89bc7b97f03b303a481')throw Error('survivor source');
let lastWord=0,gap=0,place=1;const words=[];
for(const b of rawWords){gap+=(b&127)*place;if(b&128){place*=128;continue;}
  if(!gap)throw Error('nonpositive survivor gap');lastWord+=gap;words.push(lastWord);gap=0;place=1;}
if(gap||place!==1||words.length!==33840)throw Error('incomplete survivor data');
const cap=physicalUpper23();
if(hash(cap)!=='511ce8dcfb0d3f8dddde86a7bafcba41d5185943ff7c9fc67d1538a937e3a110')throw Error('capacity table');
if(mode==='partitions'){
  const {partitionObserver,encodeExceptions}=await import('./partition-choice/observer.mjs');
  const observer=partitionObserver(),checker=physicalCuts(footprint.yes.map(r=>r[0]),cap,observer);
  const verify=physicalAudit(tree,words,checker,observer.covered);
  mkdirSync(target,{recursive:true});
  for(let j=first;j<last;j++){
    const name=String(j*65536).padStart(7,'0'),src=join(here,'output',name);
    const r=json(src+'.json'),plan=Buffer.from(readFileSync(src+'.b64','utf8').trim(),'base64');
    if(hash(plan)!==r.sha256)throw Error('source forest');
    const result=verify.range(plan,r),choice=observer.take(),bytes=encodeExceptions(choice.records,r.lo);
    if(choice.counts.seeds.reduce((a,b)=>a+b,0)!==result.shared_cuts||
      choice.counts.words.reduce((a,b)=>a+b,0)!==result.mixed_words||
      choice.counts.prefixes.reduce((a,b)=>a+b,0)!==result.geometric_work.physical_prefixes)throw Error('partition totals');
    const info={lo:r.lo,hi:r.hi,counts:choice.counts,exceptions:choice.records.length,bytes:bytes.length,sha256:hash(bytes)};
    writeFileSync(join(target,name+'.b64'),Buffer.from(bytes).toString('base64')+'\n');
    writeFileSync(join(target,name+'.json'),JSON.stringify(info)+'\n');
    console.log(JSON.stringify(info));
  }
}else if(mode==='hybrid'||mode==='hybrid-audit'){
  const up=Buffer.from(readFileSync(join(here,'upward','table.b64'),'utf8').trim(),'base64');
  if(hash(up)!=='053f8e20c4bfb26104dbf39589ada2637eaa295c1328a8a988118b1c19549192')throw Error('unary table');
  if(mode==='hybrid-audit'){
    const {auditHybrid}=await import('./hybrid/audit.mjs');
    const checker=physicalCuts(footprint.yes.map(r=>r[0]),cap);
    for(let j=first;j<last;j++){
      const stem=join(target,String(j*65536).padStart(7,'0')),row=json(stem+'.json');
      const raw=Buffer.from(readFileSync(stem+'.b64','utf8').trim(),'base64');
      if(hash(raw)!==row.sha256)throw Error('hybrid packet');
      console.log(JSON.stringify(auditHybrid(tree,words,up,checker,raw,row)));
    }
  }else{
    const {enrich}=await import('./hybrid/cover.mjs');
    const startSet=new Set(words),bitmap=new Uint8Array(Math.ceil(8281508/8));let ordinal=0,banked=0;
    function enumerate(id,w){if(!id)return;if(id===1){if(startSet.has(w)){bitmap[ordinal>>>3]|=1<<(ordinal&7);banked++;}ordinal++;return;}
      enumerate(tree.low[id],w);enumerate(tree.high[id],w+2**tree.level[id]);}
    enumerate(manifest.root,0);if(ordinal!==8281508||banked!==33840)throw Error('hybrid bank');
    const checker=coverRouter(tree,prepareMixed(footprint),cap,bitmap);
    mkdirSync(target,{recursive:true});
    for(let j=first;j<last;j++){const v=enrich(tree,checker,up,bitmap,j*65536,Math.min(8281508,(j+1)*65536));
      const raw=v.bytes;delete v.bytes;v.sha256=hash(raw);v.bytes=raw.length;
      const stem=join(target,String(v.lo).padStart(7,'0'));writeFileSync(stem+'.b64',Buffer.from(raw).toString('base64')+'\n');
      writeFileSync(stem+'.json',JSON.stringify(v)+'\n');console.log(JSON.stringify(v));}
  }
}else if(mode==='audit'){
  const verifier=physicalAudit(tree,words,physicalCuts(footprint.yes.map(r=>r[0]),cap));
  for(let j=first;j<last;j++){
    const stem=join(target,String(j*65536).padStart(7,'0')),row=json(stem+'.json');
    const raw=Buffer.from(readFileSync(stem+'.b64','utf8').trim(),'base64');
    if(hash(raw)!==row.sha256||row.lo!==j*65536||row.hi!==Math.min(8281508,(j+1)*65536))throw Error(stem);
    console.log(JSON.stringify({...verifier.range(raw,row),plan_sha256:row.sha256}));
  }
}else{
  const held=new Set(words),bits=new Uint8Array(Math.ceil(8281508/8));
  let ordinal=0,bank=0;
  function visit(id,base){
    if(!id)return;
    if(id===1){if(held.has(base)){bits[ordinal>>>3]|=1<<(ordinal&7);bank++;}ordinal++;return;}
    visit(tree.low[id],base);visit(tree.high[id],base+2**tree.level[id]);
  }
  visit(manifest.root,0);if(ordinal!==8281508||bank!==33840)throw Error('physical bank mismatch');
  mkdirSync(target,{recursive:true});
  const router=coverRouter(tree,prepareMixed(footprint),cap,bits);
  // This diagnostic is cumulative in the canonical 127-packet run.
  if(first>0)router.counters.max_cover=json(join(here,'output',String((first-1)*65536).padStart(7,'0')+'.json')).max_cover;
  for(let j=first;j<last;j++){
    const row=router.run(j*65536,Math.min(8281508,(j+1)*65536)),bytes=row.bytes;
    const stem=join(target,String(row.lo).padStart(7,'0'));
    const receipt={lo:row.lo,hi:row.hi,visitedWords:row.visitedWords,nodes:row.nodes,deep:row.deep,
      counts:row.counts,max_cover:row.max_cover,sha256:hash(bytes),byte_length:bytes.length};
    writeFileSync(stem+'.b64',Buffer.from(bytes).toString('base64')+'\n');
    writeFileSync(stem+'.json',JSON.stringify(receipt)+'\n');
    console.log(JSON.stringify(receipt));
  }
}
