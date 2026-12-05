import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {existsSync,mkdirSync,readFileSync,renameSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {inflateSync} from 'node:zlib';

const [kernel,corpusPath,planesPath,fragmentsPath,casesPath,outputDir,...masksPaths]=process.argv.slice(2);
const {makeVectorAlgebra,defectsOfSample}=await import(pathToFileURL(resolve(kernel)).href);
const {V,rep,neg,plus,sub}=makeVectorAlgebra();
const add=(x,y)=>plus[x*V+y],minus=(x,y)=>sub[x*V+y];
const line=(u,v)=>[rep[u],rep[v],rep[add(u,v)],rep[minus(u,v)]].sort((a,b)=>a-b);
const lineKey=(u,v)=>{const L=line(u,v);return L[0]*V+L[1]};
const read=f=>JSON.parse(readFileSync(f)),hash=b=>createHash('sha256').update(b).digest('hex');
const corpus=read(corpusPath),base=new Map(defectsOfSample(corpus.sample_record)),frags=read(fragmentsPath);
assert.equal(hash(JSON.stringify(frags)),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
const nonshort=new Set([...corpus.excluded_short_directions,...read(planesPath).additional_forbidden_shorts,1446,123,409,1123,443]);
assert.equal(nonshort.size,130);
const masks=masksPaths.map(p=>{const meta=read(p),b=inflateSync(Buffer.from(meta.bitmask_zlib_base64,'base64'));assert.equal(hash(b),meta.bitmask_sha256);return [meta.bitmask_sha256,b]});
const banned=(r,t)=>{const i=r*V+t;for(const [name,b]of masks)if(b[i>>3]&(1<<(i%8)))return name;return null};
const baseD=new Int16Array(V).fill(-1);for(const [u,s]of base)baseD[u]=s;
mkdirSync(outputDir,{recursive:true});
const rows=read(casesPath),source=hash(readFileSync(casesPath));let reports=0;
for(const {key,difference_from_base:steps,complete_vector_host:H} of rows){
  assert(/^[a-z0-9-]+$/.test(key));const dest=outputDir+'/'+key+'.json';
  if(existsSync(dest)){assert.equal(read(dest).source_sha256,source);continue;}
  const D=baseD.slice();for(const [u,s]of steps){assert.equal(D[u],-1);D[u]=s;}
  const fixed=new Set(nonshort),units=[],unique=new Set();
  for(let u=1;u<V;u++)if(D[u]>0){
    fixed.add(rep[u]);const code=lineKey(u,D[u]);if(unique.has(code))continue;
    unique.add(code);const L=line(u,D[u]);L.forEach(r=>fixed.add(r));units.push(L);
  }
  if(H){assert.equal(new Set(H).size,13);H.forEach(d=>assert(D[d]>=0));units.push(H);}
  const inUnits=Array.from({length:V},()=>[]);units.forEach((L,k)=>L.forEach(p=>inUnits[p].push(k)));
  let proof=null,expanded=0,checked=0;
  for(const [i,[_seed,F]]of frags.entries()){
    checked++;
    const P=[...F],inside=new Set(P),joins=[];
    for(let j=1;j<P.length&&P.length<28;j++)for(let a=0;a<j;a++){
      const x=P[a],y=P[j],s=D[minus(x,y)];if(s<0)continue;
      const z=minus(s,add(x,y));if(inside.has(z))continue;
      inside.add(z);P.push(z);joins.push([x,y,z]);if(P.length===28)break;
    }
    if(joins.length)expanded++;
    let terminal=null;
    if(P.length>=28)terminal={type:'oversized',size:P.length};
    for(let k=0;k<P.length&&!terminal;k++){
      const x=P[k],group=new Map();
      for(let j=k+1;j<P.length&&!terminal;j++){
        const y=P[j],r=rep[minus(y,x)],z=neg[add(x,y)];
        if(inside.has(z)&&fixed.has(r)){terminal={type:'nonshort-affine-triple',points:[x,y,z],direction:r};break;}
        for(const unit of inUnits[r]){
          if(!group.has(unit))group.set(unit,[]);
          const previous=group.get(unit);
          if(previous.length>=2){terminal={type:'four-in-vector-coset',points:[x,previous[0],previous[1],y],unit:units[unit]};break;}
          if(previous.length){
            const q=previous[0],t=add(x,add(y,q));
            for(const u of [minus(x,y),minus(x,q),minus(y,q)]){
              const r=rep[u],bad=D[u]>=0&&D[u]!==t?'local-table':(!t&&fixed.has(r)?'nonshort':banned(r,t));
              if(bad){terminal={type:'noncollinear-in-vector-coset',points:[x,q,y],unit:units[unit],direction:r,proposed_sum:t,reason:bad};break;}
            }
            if(terminal)break;
          }
          previous.push(y);
        }
      }
    }
    if(terminal){proof={fragment:i,joins,terminal};break;}
  }
  const rec={key,source_sha256:source,input_extra_signed:steps,complete_vector_host:H,fragment_archive:'27d71686a8c7c40ce77423c6799938c838ef7419',
    unary_443_commit:'c98df5ddaf4af67da45474ad3ae4137f8403e577',mask_sha256:masks.map(row=>row[0]),fragments_examined:checked,expanded,proof,
    status:proof?'EXCLUDED':'UNRESOLVED',ambient_completion_proved:false};
  writeFileSync(dest+'.tmp',JSON.stringify(rec)+'\n');renameSync(dest+'.tmp',dest);reports++;
  if(proof||reports%50===0)console.log(key,rec.status,proof?.terminal?.type??'',expanded);
}
