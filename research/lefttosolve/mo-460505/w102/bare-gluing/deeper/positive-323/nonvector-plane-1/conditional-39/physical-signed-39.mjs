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
const corpus=read(corpusPath),F=read(fragmentsPath),data=read(outsidePath),manifestFile=read(firstArg),excluded=read(lastArg);
assert.equal(F.length,3481);assert.equal(hash(JSON.stringify(F)),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
const root=data.required_points,allowed=new Set([...root,...data.eligible_points]);
assert.equal(root.length,17);assert.equal(allowed.size,659);assert.equal(manifestFile.dir,1334);
const out=new Set(Array.from({length:V},(_,x)=>x).filter(x=>!allowed.has(x)||excluded.includes(x)));
assert(root.every(x=>!out.has(x)));
const baseD=new Int16Array(V).fill(-1);for(const [d,s] of defectsOfSample(corpus.sample_record))baseD[d]=s;
if(manifestFile.native_model){
 const model=manifestFile.native_model;
 assert(Number.isInteger(model.signed_id)&&model.signed_native_table.length===13);
 for(const [d,s] of model.signed_native_table){assert(d===rep[d]&&(baseD[d]===-1||baseD[d]===s));baseD[d]=baseD[neg[d]]=s;}
}
const baseNonshort=new Set(data.certified_nonshort);for(let d=1;d<V;d++)if(baseD[d]>0){baseNonshort.add(rep[d]);baseNonshort.add(rep[baseD[d]]);}
let D,nonshort;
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
function test(x){
 const P=x===null?[...root]:[...root,x],inside=new Set(P),actions=[],glued=new Set(),periods=new Set();let terminal=null;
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
mkdirSync(dir,{recursive:true});
for(const t of manifestFile.opts){
 const output=dir+'/signed-'+t+'.json';if(existsSync(output))continue;
 D=baseD.slice();nonshort=new Set(baseNonshort);
 const e=manifestFile.dir;const dirs=[e,rep[add(e,t)],rep[minus(e,t)]];
 for(const d of dirs){assert(D[d]===-1||D[d]===t);D[d]=D[neg[d]]=t;}
 if(t){nonshort.add(rep[t]);for(const d of dirs)nonshort.add(d);}
 const base=test(null), records=[];
 if(!base.terminal){
   const universe=[...allowed].filter(x=>!out.has(x)&&!base.points.includes(x)).sort((a,b)=>a-b);
   for(const x of universe)records.push(test(x));
 }
 const result={...(manifestFile.native_model?{native_id:manifestFile.native_model.signed_id}:{}),sample:323,plane:1,t,dir:e,dirs,base,records,allowed_at_start:allowed.size,
  newly_excluded_by_proved_p1_exterior:[...allowed].filter(x=>out.has(x)),ambient_completion_proved:false};
 writeFileSync(output+'.part',JSON.stringify(result)+'\n');renameSync(output+'.part',output);
 console.log(t,base.status,base.points.length,records.length,records.filter(r=>!r.terminal).length);
}
