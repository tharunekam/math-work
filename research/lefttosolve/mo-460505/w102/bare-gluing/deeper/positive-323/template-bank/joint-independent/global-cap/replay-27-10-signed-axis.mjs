import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import assert from 'node:assert/strict';
import {ambient323} from './conditional-27-10-vector-hosts.mjs';
import {prepareLinePencils,screenOneLinePencil} from './conditional-signed-line-pencil.mjs';
import {auditSignedPencil} from './audit-native-signed-pencils.mjs';
import {permanentLineClosure,oneLineClosure} from './signed-single-line-membership-closure.mjs';
const [flagsPath,labelsPath,axisArg,stage='pencil']=process.argv.slice(2),d=Number(axisArg);
if(!flagsPath||!labelsPath||!Number.isInteger(d)||!['pencil','horn'].includes(stage))throw Error('usage: node replay-27-10-signed-axis.mjs EXTERIOR_931_PHYSICAL.bin labels.bin AXIS pencil|horn');
const home=dirname(fileURLToPath(import.meta.url)),read=f=>JSON.parse(readFileSync(join(home,f))),sha=x=>createHash('sha256').update(x).digest('hex');
const g=ambient323(),N=g.n,ph=readFileSync(flagsPath),base=read('native-27-10-marked-exterior-931.json');
assert.equal(sha(ph),base.full_physical_sha256);for(const p of[931,934,1018,1419,2150,2049,2087,212]){assert.notEqual(ph[2*N+p],1);ph[2*N+p]=2;}
const cat=read('native-short-equivalences-and-1996.json').coordinate_catalogue,fixed=read('three-conditional-native-domains.json').prefixes[0].fixed[0],known=[[1,0],...fixed.cells];
const point=(i,w)=>3*cat.rows[i].reduce((n,v)=>3*n+v,0)+(cat.phases[i]+w)%3;
for(const [i,j,k]of cat.specification){const x=point(i,0),y=point(j,0),z=point(k,1),t=g.add(x,g.add(y,z));for(const [a,b]of[[x,y],[y,z],[x,z]])known.push([g.rep[g.sub(a,b)],t]);}
const pencil=read('native-27-10-line-pencils/axis-'+d+'.json');assert.equal(sha(ph),pencil.physical_sha256);
if(stage==='pencil'){
 const source=read('native-27-10-complete-vector-support.json'),absolute=JSON.parse(readFileSync(join(home,'../../../global-vector-hosts/absolute-signed-635324.json'))),unpack=(t,h)=>{const a=inflateSync(Buffer.from(t,'base64'));assert.equal(sha(a),h);return a;};
 const possible=unpack(source.positive_mask_zlib_base64,source.positive_mask_sha256),abs=unpack(absolute.bitmask_zlib_base64,absolute.bitmask_sha256),delta=unpack(base.delta_zlib_base64,base.delta_sha256);
 for(let i=0;i<possible.length;i++)possible[i]&=~(abs[i]|delta[i]);assert.equal(sha(possible),pencil.initial_possible_sha256);
 const states=prepareLinePencils(g,ph,known),domain=[],negative=[];for(let t=0;t<N;t++){const k=N*d+t;if(!(possible[k>>3]&(1<<(k&7))))continue;domain.push(t);const r=screenOneLinePencil(g,states,d,t);if(r){assert.ok(auditSignedPencil(g,ph,known,d,t));negative.push(t);}}
 assert.deepEqual(domain,pencil.prior_domain);assert.deepEqual(negative,pencil.obstructions.map(x=>x[0]));console.log(JSON.stringify({axis:d,examined:domain.length,replayed:negative.length}));
}else{
 const raw=readFileSync(labelsPath);assert.equal(sha(raw),'00b88de0cbf2052a95c7a27a8dd6d6636ca6aebcb23132cfa09f2e78a1981');const K=new Uint32Array(ph.length);for(let i=0;i<K.length;i++)K[i]=raw.readUInt32LE(4*i);
 const permanent=permanentLineClosure(g,K,ph,known);assert.equal(permanent.conflict,undefined);
 const expected=read('native-27-10-line-horn/axis-'+d+'.json');assert.deepEqual(expected.examined,pencil.remaining);assert.equal(sha(new Uint8Array(permanent.parent.buffer)),expected.base_class_sha256);
 const negative=[],open=[];for(const t of pencil.remaining){const r=oneLineClosure(g,permanent,d,t);(r.conflict?negative:open).push(t);}assert.deepEqual(negative,expected.obstructions.map(x=>x[0]));assert.deepEqual(open,expected.remaining);
 console.log(JSON.stringify({axis:d,examined:expected.examined.length,replayed:negative.length}));
}
