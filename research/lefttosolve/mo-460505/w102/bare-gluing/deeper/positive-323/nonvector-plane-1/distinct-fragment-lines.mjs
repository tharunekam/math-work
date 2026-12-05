import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync,mkdirSync,existsSync,renameSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {inflateSync} from 'node:zlib';

const [kernel,corpusPath,translatedPath,archivePath,inputPath,excludedPath,outDir,...maskPaths]=process.argv.slice(2);
const {makeVectorAlgebra,defectsOfSample}=await import(pathToFileURL(resolve(kernel)).href);
const {V,plus,sub,neg,rep}=makeVectorAlgebra(),add=(x,y)=>plus[x*V+y],minus=(x,y)=>sub[x*V+y];
const read=f=>JSON.parse(readFileSync(f)),hash=b=>createHash('sha256').update(b).digest('hex');
const corpus=read(corpusPath),F=read(archivePath),rows=read(inputPath),outside=new Set(read(excludedPath).excluded_points);
assert.equal(hash(JSON.stringify(F)),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
assert.equal(outside.size,502);assert.equal(rows.length,1677);
const base=new Int16Array(V).fill(-1);for(const [d,t]of defectsOfSample(corpus.sample_record))base[d]=t;
const fixed=new Set([...corpus.excluded_short_directions,...read(translatedPath).additional_forbidden_shorts,1446,123,409,1123,443,326,1058,484]);
assert.equal(fixed.size,133);
const masks=maskPaths.map(f=>{const a=read(f),b=inflateSync(Buffer.from(a.bitmask_zlib_base64,'base64'));assert.equal(hash(b),a.bitmask_sha256);return [a.bitmask_sha256,b];});
const violated=(r,t)=>{for(const [h,b]of masks){const k=r*V+t;if(b[k>>3]&(1<<(k%8)))return h;}return null;};
const trip=(a,b,c)=>{const r=minus(b,a),s=minus(c,a);return Math.min(r,s)*V+Math.max(r,s)};
const index=new Map();
for(const [i,[_s,F0]]of F.entries())for(let k=2;k<F0.length;k++)for(let j=1;j<k;j++)for(let l=0;l<j;l++){
 const x=F0[l],y=F0[j],z=F0[k];for(const [a,b,c]of [[x,y,z],[y,z,x],[z,x,y]]){
  const t=trip(a,b,c);if(!index.has(t))index.set(t,[]);index.get(t).push(i*V+a);
 }
}
const context={fragment_archive:'27d71686a8c7c40ce77423c6799938c838ef7419',initial_point_certificate:'4c8c19365dbff2012c5b467a7864b148fef8b4c7',input_sha256:hash(readFileSync(inputPath)),outside_sha256:hash(readFileSync(excludedPath)),mask_sha256:masks.map(k=>k[0])};
mkdirSync(outDir,{recursive:true});
function run({point,points}){
 const S=[...points],inside=new Set(S),D=base.slice(),actions=[];let terminal=null;
 for(let round=0;round<150;round++){
  let changed=false;
  for(let k=1;k<S.length&&!terminal;k++)for(let j=0;j<k;j++){
    const a=S[j],b=S[k],t=D[minus(a,b)];if(t<0)continue;
    const z=minus(t,add(a,b));if(inside.has(z))continue;inside.add(z);S.push(z);actions.push(['join',a,b,z]);changed=true;
    if(outside.has(z)){terminal={type:'outside',point:z};break;}if(S.length===28){terminal={type:'oversized'};break;}
  }
  for(let k=2;k<S.length&&!terminal;k++)for(let j=1;j<k&&!terminal;j++)for(let l=0;l<j&&!terminal;l++){
    const a=S[l],b=S[j],c=S[k],t=add(a,add(b,c)),arms=[...new Set([minus(a,b),minus(a,c),minus(b,c)].map(d=>rep[d]))];
    if(arms.every(d=>D[d]===t))continue;
    for(const enc of index.get(trip(a,b,c))??[]){
      const id=Math.floor(enc/V),shift=minus(a,enc%V),copy=F[id][1].map(p=>add(p,shift));
      const outsideWitness=copy.find(x=>outside.has(x));
      if(outsideWitness===undefined&&new Set([...S,...copy]).size<=27)continue;
      assert([a,b,c].every(x=>copy.includes(x)));
      const witness=outsideWitness===undefined?['union-over-27']:['known-outside',outsideWitness];
      const shared=copy.filter(x=>inside.has(x));
      if(shared.length>=4){terminal={type:'four-shared',id,shift,witness,shared:shared.slice(0,4)};break;}
      const included=arms.filter(d=>D[d]<0);
      actions.push(['line',id,shift,[a,b,c],witness]);
      for(const d of arms){
        const ban=violated(d,t);
        if((D[d]>=0&&D[d]!==t)||(!t&&fixed.has(d))||ban){terminal={type:'conflicting-forced-line',d,t,old_value:D[d],mask:ban};break;}
      }
      if(terminal)break;
      assert(included.length>0);
      for(const d of included){D[d]=D[neg[d]]=t;changed=true;}
      break;
    }
  }
  if(terminal||!changed)break;
 }
 const added=[];for(let d=1;d<V;d++)if(base[d]<0&&D[d]>=0&&rep[d]===d)added.push([d,D[d]]);
 return {point,actions,terminal,added_signed_projective_directions:added,final_points:S,status:terminal?'EXCLUDED':'UNRESOLVED'};
}
for(let lo=0;lo<rows.length;lo+=32){
 const hi=Math.min(lo+32,rows.length),dest=outDir+'/cases-'+String(lo).padStart(4,'0')+'-'+String(hi).padStart(4,'0')+'.json';
 if(existsSync(dest)){assert.deepEqual(read(dest).context,context);continue;}
 const records=rows.slice(lo,hi).map(run);
 writeFileSync(dest+'.tmp',JSON.stringify({context,interval:[lo,hi],records})+'\n');renameSync(dest+'.tmp',dest);
 console.log(lo,hi,records.filter(r=>r.terminal).length,records.filter(r=>r.added_signed_projective_directions.length).length);
}
