import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import assert from 'node:assert/strict';
import {generateNativeFragments} from '../generate-native-fragments.mjs';

export const study='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
export const plane=study+'/nonvector-plane-1';
export const folder=plane+'/native-pair-census/pencil-41';
export const read=path=>JSON.parse(readFileSync(path));
export const sha=bytes=>createHash('sha256').update(bytes).digest('hex');

export function inputData(){
  const domain=study+'/short-domain',spec=read(plane+'/conditional-39/signed-input-39.json');
  const exterior=read(domain+'/p1-verified-outside-520.json'),first=read(plane+'/first-census.json');
  const decoded=inflateSync(Buffer.from(first.data,'base64'));
  assert.equal(sha(decoded),first.sha256);
  const history=JSON.parse(decoded),one=read(plane+'/native-pair-census/all-eighteen.json'),two=read(plane+'/native-pair-census/native-intersections.json');
  const original=read(domain+'/nonvector-fragments.json'),raw=inflateSync(Buffer.from(original.data,'base64'));
  assert.equal(sha(raw),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
  const nonvector=JSON.parse(raw),fragments=generateNativeFragments(spec.catalogue,5).fragments;
  const ordinary=read(folder+'/census.json'),glued=read(folder+'/fragment-intersections.json');
  const plus=(a,b)=>a||b?(a+b)%3+3*plus(Math.floor(a/3),Math.floor(b/3)):0;
  const neg=x=>plus(x,x),rep=x=>Math.min(x,neg(x)),arms=(d,t)=>[...new Set([d,rep(plus(d,t)),rep(plus(d,neg(t)))])];
  for(const [id,H]of ordinary.extra_fragments){
    const bare=nonvector[id][1];assert(bare.some(x=>JSON.stringify(bare.map(y=>plus(y,neg(x))).sort((a,b)=>a-b))===JSON.stringify(H)));
    fragments.push([[],H]);
  }
  const mask=Buffer.alloc(Math.ceil(2187*2187/8));
  const packages=['nonvector','bose','pencil','symmetric','implication','conditional'].map(n=>n+'-forbidden-sums.json')
    .concat(['signed-singleton-union.json','post-p1-class-orbits.json','post-p1-affine-orbits.json','general-pair-forbidden-sums.json']);
  for(const filename of packages){const j=read(domain+'/'+filename),bits=inflateSync(Buffer.from(j.bitmask_zlib_base64,'base64'));
    assert.equal(sha(bits),j.bitmask_sha256);assert.equal(bits.length,mask.length);for(let i=0;i<mask.length;i++)mask[i]|=bits[i];}
  const put=(d,t)=>{const i=d*2187+t;mask[i>>3]|=1<<(i%8);};
  for(const d of [750,778,806])put(d,28);
  for(const x of one.new_certificates)for(const a of x.axes)put(a,x.t);
  for(const d of [901,1011,1367])put(d,709);
  for(const [d,t]of two.unique_new_forbidden_orbits)for(const a of arms(d,t))put(a,t);
  for(const t of [...ordinary.new_obstructions,55,337,349,1775,1833,...glued.new_excluded])for(const a of arms(41,t))put(a,t);
  assert.equal(sha(mask),'4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8');
  const remaining=glued.remaining.filter(t=>{const i=41*2187+t;return !(mask[i>>3]&(1<<(i%8)));});
  assert.equal(remaining.length,684);
  return {spec,exterior,history,nonvector,fragments,implications:two.certificates,mask,remaining};
}
