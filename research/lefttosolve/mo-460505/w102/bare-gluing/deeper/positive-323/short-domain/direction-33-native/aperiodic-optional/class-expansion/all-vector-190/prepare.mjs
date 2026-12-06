import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,copyFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {local153} from '../signed-native-after-153.mjs';
import {primaryPhysical} from '../verify-primary-physical-third.mjs';
import {inputs} from '../../search-optional.mjs';
import {prepareDirectionInputs,screenOneDirection} from './physical-direction.mjs';
import {generateIntrinsicTables} from './intrinsic-templates.mjs';
// The pinned native-row enumerator uses the typed-array Base64 methods. Node 22/24 may expose only Buffer.
if(typeof Uint8Array.fromBase64!=='function')Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,'base64'));
if(typeof Uint8Array.prototype.toBase64!=='function')Uint8Array.prototype.toBase64=function(){return Buffer.from(this).toString('base64');};
const A=new URL('../',import.meta.url),read=rel=>readFileSync(new URL(rel,A));
const data=rel=>JSON.parse(read(rel));
export const sha=b=>createHash('sha256').update(b).digest('hex');
export function projectedInputs(k) {
  if(k!==1660&&k!==1664)throw Error('Invalid primary');
  const E=inputs(k),g={...E.G,F:3481,D:E.baseDefects},S=local153(k,g),prior=S.mask.slice();
  const receipt=data('./after-153/secondary-disjunction-'+k+'-190.json');
  assert.equal(sha(prior),receipt.prior_sha256);
  for(const [d,t]of receipt.new_representatives)for(const a of[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){const n=a*2187+t;prior[n>>>3]|=1<<(n&7);}
  assert.equal(sha(prior),receipt.sha256);
  const part=read(receipt.partition_path);assert.equal(sha(part),receipt.partition_sha256);
  const expected=JSON.parse(part).primary_models.find(m=>m.primary===k).unclassified;
  assert.deepEqual(receipt.sources.map(s=>[s.original,s.native]),expected.map(s=>s.slice(0,2)));
  const available=Array.from({length:36},()=>new Set()),idsBySupport=Array.from({length:36},()=>[]);
  for(const row of S.bank)idsBySupport[row.support].push(row.id);
  const cases=data('../../primary-'+k+'-native-35.json').cases,second=[];
  for(const s of receipt.sources){
    const row=cases[s.original];assert.deepEqual(row.unconditioned_row,[19,s.native]);second.push(row.cells);
    const domain=Array(36).fill(null);domain[19]=[s.native];
    if(s.root_path){const raw=read(s.root_path);assert.equal(sha(raw),s.root_sha256);const v=JSON.parse(raw);
      assert.equal(v.primary,k);assert.equal(v.original_case,s.original);assert.equal(v.receipt.status,'bounded');assert.deepEqual(v.native,[19,s.native]);
      assert.equal(v.receipt.remaining_all_options.length,36);for(let i=0;i<36;i++)domain[i]=v.receipt.remaining_all_options[i];}
    for(let i=0;i<36;i++)for(const id of domain[i]??idsBySupport[i])available[i].add(id);
  }
  const native=new Uint8Array(prior.length);
  for(const row of S.bank)if(available[row.support].has(row.id))for(const[d,t]of row.cells){const n=2187*d+t;native[n>>>3]|=1<<(n&7);}
  const catalogue=data('../../fixed-host-quotient.json').catalogue,flags=primaryPhysical(k);
  return {g,catalogue,primary:E.primary,second,prior,flags,native,receipt};
}
export function prepare(k,globalDir,out) {
  mkdirSync(out,{recursive:true});
  const P=projectedInputs(k),E=prepareDirectionInputs(P.g,P.flags,P.prior,P.catalogue,P.primary,P.second,P.native);
  const global=readFileSync(join(globalDir,'forbidden.bin'));assert.equal(sha(global),'f3d06b8e9b0feb33468629be4acaa229e9ebd616312073c11a5a08f7dd966d42');
  const absolute=Buffer.from(P.prior.map((v,i)=>v|global[i])),search=Buffer.from(absolute),N=2187;
  const put=(d,t)=>{const n=N*d+t;search[n>>>3]|=1<<(n&7);};
  for(let d=1;d<N;d++)if(P.g.rep[d]===d){
    if(E.forcedNative[d])for(let t=0;t<N;t++)put(d,t);
    else if(E.known[d]>=0)for(let t=0;t<N;t++)if(t!==E.known[d])put(d,t);
    if(E.nonshort[d])put(d,0);
  }
  for(const n of['initial.txt','native.txt','nonshort.txt','templates.txt'])copyFileSync(join(globalDir,n),join(out,n));
  const expanded=[],original=readFileSync(join(globalDir,'fragments.txt'),'utf8').trim().split('\n');
  for(let f=0;f<3481;f++){const points=[];for(let x=0;x<N;x++)if(P.flags[f*N+x]===1)points.push(x);
    const [id,n,...initial]=original[f].trim().split(/\s+/).map(Number);assert.equal(id,f);assert.equal(n,initial.length);assert(initial.every(x=>points.includes(x)));
    expanded.push([f,points.length,...points].join(' '));
  }
  const globalTemplates=readFileSync(join(globalDir,'templates.txt'),'utf8').trim().split('\n').map(r=>r.trim().split(/\s+/).map(Number).join(',')).sort();
  assert.deepEqual(generateIntrinsicTables(P.primary).bank.map(row=>row.join(',')).sort(),globalTemplates);
  writeFileSync(join(out,'fragments.txt'),expanded.join('\n')+'\n');
  writeFileSync(join(out,'forbidden.bin'),search);
  writeFileSync(join(out,'conditional.bin'),absolute);writeFileSync(join(out,'native-possible.bin'),P.native);
  const known=Array.from(E.known).flatMap((v,d)=>v>=0?[[d,v]]:[]);
  const review={primary:k,partition:P.receipt.frozen_partition,remaining:P.receipt.sources.length,global_sha256:sha(global),previous_conditional_sha256:sha(P.prior),
    conditional_sha256:sha(absolute),nonnative_search_sha256:sha(search),native_upper_sha256:sha(P.native),primary_flags_sha256:sha(P.flags),
    native_only:Array.from(E.forcedNative).flatMap((v,d)=>v?[d]:[]),known_nonshort:Array.from(E.nonshort).flatMap((v,d)=>v?[d]:[]),known_signed:known};
  writeFileSync(join(out,'input.json'),JSON.stringify(review)+'\n');return review;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [mode,key,...args]=process.argv.slice(2),k=Number(key);
  if(mode==='export'){const result=prepare(k,args[0],args[1]);console.log(JSON.stringify({primary:k,signed:result.conditional_sha256,search:result.nonnative_search_sha256}));}
  else if(mode==='direction'){const p=projectedInputs(k),e=prepareDirectionInputs(p.g,p.flags,p.prior,p.catalogue,p.primary,p.second,p.native);
    const tables=generateIntrinsicTables(p.primary);for(const arg of args)console.log(JSON.stringify(screenOneDirection(e,Number(arg),tables)));}
  else throw Error('Use export primary global-data output-dir, or direction primary axes...');
}
