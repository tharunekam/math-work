import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {ambientStart} from '../../ambient-pencils/verify-ambient.mjs';
import {binaryRound,inspectBinary} from './verify-all-lines.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');

export function oneSignedBranch(g,base,hosts,round,inspect,hash,cap=6){
 let current=base;const waves=[];
 for(let n=0;n<cap;n++){const z=round(g,current.K,current.flags,hosts),w={edges:z.edges,merges:z.merges};
  if(z.conflict){const steps=inspect(g,current.K,current.flags,hosts,z.conflict);waves.push({...w,conflict:z.conflict,physical_steps:steps});return {status:'excluded',waves};}
  w.positive=z.positive;w.negative=z.negative;w.flags=hash(z.flags);w.classes=hash(new Uint8Array(z.K.buffer));waves.push(w);current=z;if(!z.positive)return {status:'closed_under_assigned_lines',waves};
 }
 return {status:'bounded',waves};
}

export function completePrimary(directory,k) {
 const {E,g,state}=ambientStart(directory,k),p=read('all-lines-primary-'+k+'.json'),ex=read('primary-'+k+'-physical.json').result;
 const bytes=Buffer.from(ex.ordered_new_exteriors_base64,'base64'),flags=state.flags.slice();let prev=-1,value=0,w=1;
 for(const c of bytes){value+=(c&127)*w;if(c&128){w*=128;continue;}prev+=value+1;assert.equal(flags[prev],0);flags[prev]=2;value=0;w=1;}
 assert.equal(w,1);assert.equal(hash(flags),p.initial_flags);assert.equal(hash(new Uint8Array(state.K.buffer)),p.initial_classes);
 let current={K:state.K,flags};
 if(p.status!=='closed')throw Error('Primary has no admissible fixed point');
 for(const entry of p.waves){const next=binaryRound(g,current.K,current.flags,[E.primary],true);assert.equal(!!next.conflict,false);assert.equal(hash(next.flags),entry.flags);assert.equal(hash(new Uint8Array(next.K.buffer)),entry.classes);current=next;}
 return {g,E,state:current,primary:E.primary};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [directory,v,...files]=process.argv.slice(2),k=Number(v);
 if(!directory||![1660,1664].includes(k)||!files.length)throw Error('Usage: node verify-native-signed-closure.mjs INPUT_DIRECTORY 1660|1664 RECORD.json ...');
 const {g,state,primary}=completePrimary(directory,k),data=read('../../primary-'+k+'-native-35.json').cases;
 for(const filename of files){const r=JSON.parse(readFileSync(filename)),row=data[r.original_case];assert.equal(r.primary,k);assert.equal(row.outcome,'retained');assert.deepEqual(row.unconditioned_row,r.native_support_and_id);
  const fixed=[primary,row.cells];let current=state;
  for(const w of r.result.waves){if(w.conflict){assert.equal(inspectBinary(g,current.K,current.flags,fixed,w.conflict),w.physical_steps);continue;}
   const q=binaryRound(g,current.K,current.flags,fixed,true);assert.equal(q.conflict,undefined);assert.equal(hash(q.flags),w.flags);assert.equal(hash(new Uint8Array(q.K.buffer)),w.classes);assert.deepEqual([q.edges,q.merges,q.positive,q.negative],[w.edges,w.merges,w.positive,w.negative]);current=q;
  }
  const last=r.result.waves.at(-1);if(r.result.status==='excluded')assert.ok(last.conflict);if(r.result.status==='closed_under_assigned_lines')assert.equal(last.positive,0);
  console.log(JSON.stringify({primary:k,case:r.original_case,status:r.result.status,rounds:r.result.waves.length,physical_path:last.physical_steps}));
 }
}
