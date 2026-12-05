import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {dirname,join} from 'node:path';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import assert from 'node:assert/strict';
import './node-base64-compat.mjs';
import {ambient323,intrinsic323,prescribed323,scanConditionalHosts} from './conditional-27-10-vector-hosts.mjs';
import {allTemplateTables} from '../../../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs';
import {rebuildNativeRows} from './native-quotient-enumeration.mjs';

const [physicalFile]=process.argv.slice(2);
if(!physicalFile)throw Error('usage: run verify-native-27-10-direction-domains.mjs INPUT_DIR FLAGS, then node verify-conditional-27-10-vector-hosts.mjs FLAGS');
const here=dirname(fileURLToPath(import.meta.url)),read=n=>JSON.parse(readFileSync(join(here,n))),sha=b=>createHash('sha256').update(b).digest('hex');
const binary=(data,expected)=>{const row=inflateSync(Buffer.from(data,'base64'));assert.equal(sha(row),expected);return row;};
const n=2187,F=3481,flags=readFileSync(physicalFile);
assert.equal(flags.length,n*F);assert.equal(sha(flags),'69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e');
const fragments=Array.from({length:F},(_,f)=>{const points=[];for(let x=0;x<n;x++)if(flags[n*f+x]===1)points.push(x);return points;});
const cat=read('native-short-equivalences-and-1996.json').coordinate_catalogue;
const bank=read('native-36-original-survivor-bitmaps.json'),root=read('three-conditional-native-domains.json').prefixes[0].fixed[0];
const signed=read('native-27-10-all-direction-domains.json'),possible=binary(signed.possible_zlib_base64,signed.positive_signed_sha256);
const g=ambient323(),local=intrinsic323(g),req=prescribed323(g,fragments),pi=read('native-27-10-all-nonnative-vector-hosts.json'),env=new Uint8Array(possible.length);
const allTemplates=allTemplateTables().balanced.map(x=>x.join(',')).sort(),expanded=[];
for(const [a,b,c]of local.models)for(let sign=0;sign<8;sign++){
 const row=new Uint8Array(13);[a,b,c].forEach((j,k)=>{const orbit=local.long[j];for(const i of orbit.axes)row[i]=(sign>>k)&1?g.opp[orbit.hole]:orbit.hole;});expanded.push(row.join(','));
}
assert.deepEqual(expanded.sort(),allTemplates);
let end=0;for(const [lo,hi,name,digest]of pi.ranges){assert.equal(lo,end);const record=read(name),r=scanConditionalHosts(g,local,req,cat,root,possible,lo,hi);assert.equal(sha(r.envelope),digest);for(const [key,v]of Object.entries(r.counts))assert.equal(v,record[key]);for(let j=0;j<env.length;j++)env[j]|=r.envelope[j];end=hi;}
assert.equal(end,925771);assert.equal(sha(env),pi.possible_sha256);
const disj=read('native-27-10-disjunctive-native-domains.json').supports.map(v=>Buffer.from(v.survivor_bitmap,'base64')),nativeCounts=Array(36).fill(0);
const available=(d,t)=>{const k=n*d+t;return possible[k>>3]>>(k&7)&1;};
rebuildNativeRows(cat,bank.supports,nativeCounts.map(()=>new Set()),m=>{
 const j=m.id-1;if(!(disj[m.support][j>>3]&(1<<(j&7)))||!m.cells.every(([d,t])=>available(d,t)))return;nativeCounts[m.support]++;
 for(const [d,t]of m.cells){const bit=n*d+t;env[bit>>3]|=1<<(bit&7);}
});
const expected=read('native-27-10-complete-vector-support.json');assert.deepEqual(nativeCounts,expected.necessary_native_signed_rows);assert.equal(sha(env),expected.positive_mask_sha256);
for(let j=0;j<env.length;j++){assert.equal(env[j]&~possible[j],0);env[j]=possible[j]&~env[j];}assert.equal(sha(env),expected.new_obstructions_sha256);
console.log(JSON.stringify({checked_rows:3744,checked_spaces:end,retained_cells:expected.remaining_positive_cells,conditionally_rejected:expected.new_impossible_conditional_cells}));
