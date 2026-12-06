import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {readSixFlatContext} from './project-all-marked-sixflat-signed-axes.mjs';
import {applySixMask} from './resume-conditioned-sixflat-search.mjs';
import {signedSixFlatNode,runSixTree} from './solve-marked-sixflat-signed-planes.mjs';
import {signedPhysicalProjection} from './project-conditional-signed-sixflat-flags.mjs';
import {prepare} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';

const [dir,prior,limit,out,universalExtension]=process.argv.slice(2),budget=Number(limit);
if(universalExtension!==undefined && universalExtension!=='signed-636174') throw Error('Unknown ambient extension');
if(!dir||!prior||!out||!Number.isSafeInteger(budget)||budget<1||budget>1024)throw Error('Expected STUDY_DIR PRIOR_PATH BUDGET OUTPUT');
const hash=x=>createHash('sha256').update(x).digest('hex');
const raw=readFileSync(prior),old=JSON.parse(raw),root=old.root_total;
if(old.case!=='bare-P1-in-marked-six-flat'||!Number.isSafeInteger(root)||root<0||root>=2187||!Array.isArray(old.pending)||!old.pending.length||old.pending.some(p=>!p.length||p[0][0]!==314||p[0][1]!==root))throw Error('Wrong six-flat root or empty frontier');

const read=n=>JSON.parse(readFileSync(join(dir,n)));
const c=readSixFlatContext(dir),p=prepare();
const full=read('ambient-mining/absolute-signed-636101.json');
const bitmap=inflateSync(Buffer.from(full.bitmask_zlib_base64,'base64'));
if(hash(bitmap)!=='070aa3ed030b4f2e39979c0be57294aa8d6ece8b1bcf6f94b73fb9e022198ddf')throw Error('Incorrect universal signed mask');
let universalCellCount=636101;
if(universalExtension==='signed-636174'){
  const {loadInputs,replay}=await import('./ambient-mining/signed-gluing/verify.mjs');
  const verified=loadInputs(),ambient=verified.negative;
  if(ambient.length!==bitmap.length)throw Error('Bitmap length mismatch');
  bitmap.set(ambient);
  const packet=read('ambient-mining/signed-gluing/checkpoints/0-100.json');
  const excluded=replay(packet,verified).filter(r=>r.terminal);
  if(excluded.length!==6 || packet.lo!==0 || packet.hi!==100)throw Error('Incomplete new ambient case proofs');
  const A=verified.A;
  let added=0;
  for(const row of excluded){
    const d=Math.floor(row.code/2187),t=row.code%2187;
    for(const a of new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])){
      const k=a*2187+t,b=1<<(k&7);
      if(!(bitmap[k>>3]&b)){bitmap[k>>3]|=b;added++;}
    }
  }
  if(added!==18)throw Error('Inconsistent signed-family propagation');
  universalCellCount=636156+added;
}
c.absolute=bitmap;
applySixMask(c,read('sixflat-all-root-signed-projection.json').excluded_canonical_orbits);
const mf=read('ambient-mining/signed-closure-clause-manifest.json');
let clauses=0;
for(const b of mf.blocks){
  const content=readFileSync(join(dir,'ambient-mining',b.path));
  if(hash(content)!==b.sha256)throw Error('Incorrect signed deletion certificate');
  const block=JSON.parse(content);
  if(block.start!==clauses||block.rows.length!==b.count)throw Error('Noncontiguous signed deletion archive');
  for(const row of block.rows)c.clauses.push({cells:row.cells});
  clauses+=block.rows.length;
}
if(clauses!==8453)throw Error('Wrong number of learned signed clauses');
const phys={F:p.physical,fr:p.fragments},conditional=signedPhysicalProjection(c,phys,[[314,root]]);
c.localPhysical=conditional.flags.subarray(4374,6561);
c.glue=translatedFragmentScreen(p.fragments.map((v,k)=>[v[0],conditional.rows[k],v[2]]),conditional.flags);
const tree=conditional.conflicts.length?
  {initial_pending:old.pending,nodes:[{path:[[314,root]],end:['conditional-physical-contradiction',conditional.conflicts]}],pending:[]}:
  runSixTree(signedSixFlatNode,c,old.pending,budget);
const answer={case:old.case,root_total:root,wave:old.wave+1,previous_sha256:hash(raw),
  unconditional_signed_cells:universalCellCount,additional_signed_clauses:clauses,conditional_physical_positive:conditional.newPositive.length,
  conditional_physical_negative:conditional.newNegative.length,...tree};
writeFileSync(out,JSON.stringify(answer)+'\n');
