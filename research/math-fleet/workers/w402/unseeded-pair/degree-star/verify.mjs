import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {verifyRoot} from './replay-uncompressed.mjs';
import {replaySeed} from './replay-marked.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const H=s=>createHash('sha256').update(s).digest('hex');
const receipt=JSON.parse(read('./subcubic.json')),raw=read('./subcubic.pivots').trimEnd(),encoded=read('./SubcubicData.lean');
if(H(raw)!==receipt.subcubic.tape_sha256||H(encoded)!==receipt.kernel_data_sha256)throw Error('source digest mismatch');
const full=verifyRoot([0,0],Array.from(raw,x=>parseInt(x,36)),20,true);
if(full.position!==74874||full.decisions.paths!==14116483||full.decisions.dead!==31831)throw Error('complete search mismatch');
for(const post of [false,true]){
  const r=await replaySeed(encoded,[0,0],{},true,async()=>{},post);
  if(r.report.nodes!==16270||r.report.copies!==1405||r.report.finalOffset!=='17887966248609204'||r.report.guardFailures!==0)throw Error('compacted traversal mismatch');
  if(post&&(r.testedChildren!==49806||r.keptChildren!==16269))throw Error('filtered child mismatch');
  console.log(JSON.stringify({post,report:r.report,tested:r.testedChildren,kept:r.keptChildren}));
}
const {assemble}=await import('./assemble.mjs');
const input=["DegreeStar","FilterChildren","SubcubicPhysical","MarkedHigh","SubcubicData","SubcubicGround"].map(name=>read('./'+name+'.lean'));
const result=assemble(read('../memo/positive-subgraphs/antichain/candidate.lean'),input);
if(result!==read('./SubcubicResearch.lean')||H(result)!==receipt.single_file.sha256)throw Error('combined source identity changed');
