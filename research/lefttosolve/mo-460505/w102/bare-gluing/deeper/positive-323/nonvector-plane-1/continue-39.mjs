import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {existsSync,mkdirSync,readFileSync,renameSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {inflateSync} from 'node:zlib';

const [kernel,corpusPath,translatedPath,fragmentsPath,outsidePath,dir,firstArg,lastArg,...maskPaths]=process.argv.slice(2);
const {makeVectorAlgebra,defectsOfSample}=await import(pathToFileURL(resolve(kernel)).href);
const {V,rep,neg,plus,sub}=makeVectorAlgebra();
const add=(x,y)=>plus[x*V+y],minus=(x,y)=>sub[x*V+y];
const read=p=>JSON.parse(readFileSync(p)),hash=b=>createHash('sha256').update(b).digest('hex');
const corpus=read(corpusPath),F=read(fragmentsPath),sealed=read(outsidePath);
assert.equal(F.length,3481);assert.equal(hash(JSON.stringify(F)),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
const root=sealed.protected_plane_points;const initialNine=[0,9,1132,1376,1541,1549,1711,1784,1860];assert(initialNine.every(x=>root.includes(x)));assert.equal(root.length,new Set(root).size);
assert.deepEqual(initialNine.map(x=>add(x,892)).sort((a,b)=>a-b),F[2][1]);
assert.equal(sealed.additional_point,39);assert.equal(sealed.ancestor_record.point,39);assert.equal(sealed.ancestor_record.terminal,null);assert.deepEqual([...sealed.ancestor_record.points].sort((a,b)=>a-b),root);
const out=new Set(sealed.excluded_points),unknown=Array.from({length:V},(_,i)=>i).filter(x=>!out.has(x)&&!root.includes(x));
assert.equal(out.size,502);assert.equal(root.length,17);assert.equal(unknown.length,1668);
const D=new Int16Array(V).fill(-1);for(const [d,s]of defectsOfSample(corpus.sample_record))D[d]=s;
const nonshort=new Set([...corpus.excluded_short_directions,...read(translatedPath).additional_forbidden_shorts,1446,123,409,1123,443,326,1058,484,52]);
assert.equal(nonshort.size,134);
for(let d=1;d<V;d++)if(D[d]>0){nonshort.add(rep[d]);nonshort.add(rep[D[d]]);}
const masks=maskPaths.map(p=>{const m=read(p),b=inflateSync(Buffer.from(m.bitmask_zlib_base64,'base64'));assert.equal(hash(b),m.bitmask_sha256);return [m.bitmask_sha256,b];});
const nonlinear=(x,y,z)=>{const s=add(x,add(y,z));for(const d of [minus(x,y),minus(x,z),minus(y,z)]){
  if(D[d]>=0&&D[d]!==s)return ['prescribed',rep[d],s];if(!s&&nonshort.has(rep[d]))return ['nonshort',rep[d],s];
  const i=rep[d]*V+s;for(const [h,b]of masks)if(b[i>>3]&(1<<(i%8)))return [h,rep[d],s];
}return null;};
const translatedTriple=(a,b,c)=>{let u=minus(b,a),v=minus(c,a);return Math.min(u,v)*V+Math.max(u,v);};
const index=new Map();
for(const [id,[_seed,P]] of F.entries()){
  for(let k=2;k<P.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
    const a=P[i],b=P[j],c=P[k];for(const [x,y,z]of [[a,b,c],[b,a,c],[c,a,b]]){
      const key=translatedTriple(x,y,z);if(!index.has(key))index.set(key,[]);index.get(key).push(id*V+x);
    }
  }
}
const manifest={fragment_archive:'27d71686a8c7c40ce77423c6799938c838ef7419',input_outside_sha256:hash(readFileSync(outsidePath)),negative_masks:masks.map(r=>r[0]),nonshort_additions:[123,409,1123,443,326,1058,484,52],input_order_sha256:hash(JSON.stringify(unknown))};
const first=Number(firstArg),last=Number(lastArg);assert(first>=0&&last<=unknown.length&&first<last);mkdirSync(dir,{recursive:true});
function test(x){
 const P=[...root,x],inside=new Set(P),actions=[],glued=new Set(),periods=new Set();let terminal=null;
 const addPoint=z=>{if(inside.has(z))return false;P.push(z);inside.add(z);if(out.has(z))terminal={type:'known-outside',point:z};else if(P.length===28)terminal={type:'oversized'};return true;};
 for(let round=0;round<V;round++){
  const initial=P.length,periodCount=periods.size;
  for(let j=1;j<P.length&&!terminal;j++)for(let i=0;i<j;i++){
    const a=P[i],b=P[j],d=minus(a,b),t=D[d];if(t<0)continue;
    const z=minus(t,add(a,b));if(addPoint(z))actions.push(['join',a,b,z]);if(terminal)break;
  }
  if(terminal)break;
  const overlaps=new Map();
  for(let j=1;j<P.length&&!terminal;j++)for(let i=0;i<j;i++){
    const a=P[i],b=P[j],delta=minus(b,a),r=rep[delta],q=delta===r?b:a;
    const c=neg[add(a,b)];if(inside.has(c)&&nonshort.has(r)){terminal={type:'nonshort-affine-triple',points:[a,b,c],direction:r};break;}
    if(!overlaps.has(r))overlaps.set(r,[]);overlaps.get(r).push(q);
  }
  if(terminal)break;
  for(const [r,G]of overlaps){
    if(G.length<3||periods.has(r))continue;
    const witness=G.slice(0,G.length>=4?4:3),reason=witness.length===3?nonlinear(...witness):null;
    if(witness.length===3&&!reason)continue;
    actions.push(['period',r,witness,reason]);periods.add(r);
    if(nonshort.has(r)||periods.size>1){terminal={type:nonshort.has(r)?'nonshort-period':'two-periods',direction:r};break;}
  }
  for(const r of periods){if(terminal)break;for(let i=0;i<P.length&&!terminal;i++)for(const d of [r,neg[r]]){
    const z=add(P[i],d);if(addPoint(z))actions.push(['translate',P[i],d,z]);if(terminal)break;
  }}
  for(let k=2;k<P.length&&!terminal;k++)for(let j=1;j<k&&!terminal;j++)for(let i=0;i<j&&!terminal;i++){
    const a=P[i],b=P[j],c=P[k],rigid=nonlinear(a,b,c);
    for(const encoded of index.get(translatedTriple(a,b,c))??[]){
      const id=Math.floor(encoded/V),shift=minus(a,encoded%V),tag=id*V+shift;if(glued.has(tag))continue;
      const copy=F[id][1].map(v=>add(v,shift));const intersection=copy.filter(z=>inside.has(z));
      if(copy.length===intersection.length){glued.add(tag);continue;}
      assert(intersection.includes(a)&&intersection.includes(b)&&intersection.includes(c));
      if(!rigid&&intersection.length<4)continue;
      actions.push(['glue',id,shift,rigid?[a,b,c]:intersection.slice(0,4),rigid]);glued.add(tag);
      for(const z of copy){addPoint(z);if(terminal)break;}if(terminal)break;
    }
  }
  if(terminal||(P.length===initial&&periods.size===periodCount))break;
 }
 return {point:x,points:P,actions,terminal,status:terminal?'EXCLUDED':'UNRESOLVED'};
}
for(let begin=first;begin<last;begin+=16){
 const end=Math.min(last,begin+16),name=dir+'/points-'+String(begin).padStart(4,'0')+'-'+String(end).padStart(4,'0')+'.json';
 if(existsSync(name)){const old=read(name);assert.deepEqual(old.manifest,manifest);continue;}
 const cases=unknown.slice(begin,end).map(test),doc={sample:323,plane:1,unknown_index_range:[begin,end],manifest,cases,ambient_completion_proved:false};
 writeFileSync(name+'.tmp',JSON.stringify(doc)+'\n');renameSync(name+'.tmp',name);
 console.log(begin,end,cases.filter(v=>v.terminal).length,Math.max(...cases.map(v=>v.points.length)));
}
