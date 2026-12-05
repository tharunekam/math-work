// Enumerate local 27-point vector planes for the two conditional line orbits on bare specimen 323.
import {readFileSync, writeFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {makeVectorAlgebra, defectsOfSample} from './stabilized-hulls.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const read = name => JSON.parse(readFileSync(join(here, name)));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
function generateFragments(g,mask,ns,orbits,archive){
  const {V,neg,rep,add,sub:minus}=g,input=g.bare,baseNonshort=new Set([...ns.keys()].filter(i=>ns[i]));
  const D = new Int16Array(V).fill(-1), nonshort=new Uint8Array(V);
  for(const [u,t]of input){D[u]=t;if(t)nonshort[rep[u]]=1;}
  for(const u of baseNonshort)nonshort[u]=1;
  for(const [a,t] of orbits){for(const r of [a,add(a,t),minus(t,a)])for(const u of [r,neg[r]]){if(D[u]>=0&&D[u]!==t)throw Error('conflicting premise');D[u]=t;nonshort[rep[u]]=1;}nonshort[rep[t]]=1;}
  const present=[...D].flatMap((t,u)=>t>=0?[u]:[]);
  const nonlinear=(x,y,z)=>{
    const total=add(x,add(y,z));
    for(const v of [minus(x,y),minus(x,z),minus(y,z)]){
      const k=rep[v]*V+total;if((mask[k>>3]&(1<<(k&7)))||(D[v]>=0&&D[v]!==total)||(total===0&&nonshort[rep[v]]))return true;
    }
    return false;
  };
  function normal(a,b,c){
    let best=V*V,at=0;
    for(const [x,y,z]of [[a,b,c],[b,c,a],[c,a,b]]){
      const p=minus(y,x),q=minus(z,x),n=Math.min(p,q)*V+Math.max(p,q);
      if(n<best){best=n;at=x;}
    }
    return [best,at];
  }
  function direct(seed){
    const points=[...new Set(seed)], inside=new Set(points);
    for(let i=1;i<points.length;i++)for(let j=0;j<i;j++){
      const x=points[i],y=points[j],t=D[minus(x,y)];
      if(t<0)continue;
      const z=minus(t,add(x,y));
      if(!inside.has(z)){inside.add(z);points.push(z);if(points.length===28)return points;}
    }
    return points;
  }
  const fragments=[],signatures=new Set(),roots=new Set();
  for(let i=1;i<present.length;i++)for(let j=0;j<i;j++){
    const a=present[i],b=present[j];if(!nonlinear(0,a,b))continue;
    const [key]=normal(0,a,b);if(roots.has(key))continue;roots.add(key);
    const seed=[0,Math.floor(key/V),key%V],points=direct(seed);
    if(points.length<4)continue;
    let signature;
    for(const at of points){const s=points.map(x=>minus(x,at)).sort((a,b)=>a-b).join(',');if(signature===undefined||s<signature)signature=s;}
    if(signatures.has(signature))continue;signatures.add(signature);fragments.push({seed,points});
  }
  for(let id=0;id<archive.length;id++)fragments.push({seed:archive[id].slice(0,3),points:direct(archive[id]),aid:id});
return {fragments,D,nonshort}}

function hostCensus(g,mods,mask,nonshort,frags,targetArms){const {V,rep,add,sub,neg}=g;function span(X){let a=[0],inside=new Set(a);for(const x of X)if(!inside.has(x)){let old=a.length;for(let i=0;i<old;i++){const u=add(a[i],x),v=sub(a[i],x);a.push(u,v);inside.add(u);inside.add(v)}}return a.sort((a,b)=>a-b)}
 const D=g.D.slice();for(const [d,t]of mods){for(const r of [d,add(t,d),sub(t,d)])D[r]=D[neg[r]]=t;nonshort[rep[t]]=1;}
 const supports=[],ds=new Set();for(let x=1;x<V;x++)if(D[x]>0&&!ds.has(x)){const t=D[x];const B=span([x,t]);supports.push(B);for(const y of B)if(D[y]===t)ds.add(y)}
 const triples=new Map();function lkey(a,b){if(rep[a]===rep[b])return -1-rep[a];let u=[rep[a],rep[b],rep[add(a,b)],rep[sub(a,b)]].sort((x,y)=>x-y);return u[0]*V+u[1]}
 for(let f=0;f<frags.length;f++){const points=Array.isArray(frags[f])?frags[f]:frags[f].points,B=span(points.map(p=>sub(p,points[0])));if(B.length<27)continue;const exact=B.length===27?B.join(','):'';for(let i=2;i<points.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){const x=points[i],y=points[j],z=points[k],p=sub(x,y),q=sub(x,z),a=rep[p],t=add(x,add(y,z)),key=lkey(p,q);const m=triples.get(key)||new Map();const id=exact+';'+a+','+t;if(!m.has(id))m.set(id,[exact,a,t,f,[x,y,z]]);triples.set(key,m)}}
 function testHost(B,d,t){const G=new Set(B),key=B.join(','),dirs=B.filter(x=>x&&rep[x]===x);const requirements=new Map(), banned=(r,u)=>!!(mask[(r*V+u)>>3]&(1<<((r*V+u)&7)))||(!u&&nonshort[r]);for(const support of supports){const n=support.filter(x=>G.has(x)).length;if(n>1&&n<9)return {s:'native'}}function put(r,u){if(!G.has(u)||banned(r,u)||(requirements.has(r)&&requirements.get(r)!==u))return false;requirements.set(r,u);return true}for(const a of dirs)if(D[a]>=0&&!put(a,D[a]))return{s:'base'};
 const keys=new Set(dirs.map(a=>-1-a));for(let i=1;i<dirs.length;i++)for(let j=0;j<i;j++)keys.add(lkey(dirs[i],dirs[j]));
 for(const id of keys)for(const [ex,a,u,f,T]of (triples.get(id)||new Map()).values())if(ex!==key){for(const r of [a,rep[add(a,u)],rep[sub(u,a)]])if(!put(r,u))return{s:'fragment',f,T,clashing:r,t:u}}
 const options=[];for(let a of dirs){if((!requirements.has(a)||requirements.get(a)===0)&&!banned(a,0))options.push([[a],0]);for(const u of B)if(u&&rep[u]!==a){const arms=[a,rep[add(u,a)],rep[sub(u,a)]].sort((x,y)=>x-y);if(a!==arms[0]||arms.some(r=>banned(r,u)||(requirements.has(r)&&requirements.get(r)!==u)))continue;options.push([arms,u])}}
 const per=Object.fromEntries(dirs.map(x=>[x,options.filter(([A])=>A.includes(x))])),used=new Map(),valid=[];let full=0;
 function good(){for(let i=1;i<B.length;i++)for(let j=1;j<i;j++){const x=B[i],y=B[j],list=[0,x,y],inside=new Set(list);for(let p=1;p<list.length;p++)for(let q=0;q<p;q++){const a=list[p],b=list[q],c=sub(used.get(rep[sub(a,b)]),add(a,b));if(!inside.has(c)){inside.add(c);list.push(c)}}if(list.length>3&&list.length<27)return false}return true}
 function rec(){if(used.size===13){full++;if(good())valid.push(dirs.map(a=>[a,used.get(a)]));return}let optionsNow;for(const r of dirs)if(!used.has(r)){const opts=per[r].filter(([A])=>A.every(a=>!used.has(a)));if(!opts.length)return;if(optionsNow===undefined||opts.length<optionsNow.length)optionsNow=opts}for(const[A,u]of optionsNow){for(const a of A)used.set(a,u);rec();for(const a of A)used.delete(a)}}
 rec();return {s:valid.length?'survives':'no-design',required:[...requirements],full,valid}}
 const output=[];for(const[d,t]of targetArms){const G=span([d,t]),used=new Set(G),rows=[];for(let v=1;v<V;v++)if(!used.has(v)){const B=span([d,t,v]);for(const x of B)used.add(x);rows.push({v,B,...testHost(B,d,t)})}output.push({d,t,rows})}return output}
const algebra = makeVectorAlgebra();
const {V,neg,rep,plus} = algebra;
const add = (x,y) => plus[x*V+y], sub = (x,y) => algebra.sub[x*V+y];
const bare = defectsOfSample(read('direct-census.json').sample_record);
const D = new Int16Array(V).fill(-1);
for (const [d,t] of bare) D[d] = t;
const F = JSON.parse(inflateSync(Buffer.from(read('nonvector-fragments.json').data,'base64'))).map(row=>row[1]);
const g = {V,neg,rep,add,sub,bare,D,F};
const mask = new Uint8Array(Math.ceil(V*V/8)), nonshort = new Uint8Array(V);
const roots = read('bare-unconditional-merged-planes.json').facts;
for (const n of ['nonvector','bose','pencil','symmetric','implication','conditional'].map(n=>n+'-forbidden-sums.json').concat(['peer-singleton-delta.json','signed-singleton-union.json'])) {
  const doc = read(n);
  const bytes = inflateSync(Buffer.from(doc.bitmask_zlib_base64,'base64'));
  if (sha(bytes)!==doc.bitmask_sha256 || bytes.length!==mask.length) throw Error('Incorrect input mask '+n);
  for (let i=0;i<bytes.length;i++) mask[i] |= bytes[i];
}
for (const fact of roots) {
  for (const d of fact.required_signed_differences) {
    const k = rep[d]*V+fact.possible_line_sum;
    mask[k>>3] |= 1<<(k&7);
  }
}
for (const d of [...read('nonvector-forbidden-sums.json').nonshort_inputs_including_native_arms,443,326,1058,484,52]) nonshort[d]=1;
const orbits=[[423,2184],[414,2186]];
const seeds = generateFragments(g,mask,nonshort,orbits,roots.map(f=>f.unconditionally_coplanar_points));
const checked = hostCensus(g,orbits,mask,nonshort,seeds.fragments.concat(F),orbits);
const archive = read('conditional-423-vector-models.json');
for (let i=0;i<checked.length;i++){
  const rows = checked[i].rows.filter(r=>r.valid?.length), expected=archive.collections[i];
  if (rows.length!==expected.supports.length) throw Error('Different vector-support list');
  for (let n=0;n<rows.length;n++){
    const use=rows[n], target=expected.supports[n], bytes=[];
    for (const design of use.valid) for (const [axis,t] of design) bytes.push(use.B.indexOf(t));
    if (target.v!==use.v || target.count!==use.valid.length || Buffer.from(bytes).toString('base64')!==target.models) throw Error('Model mismatch '+i+' '+n);
  }
  console.log('Verified signed local models under the joint assumption',checked[i].d,rows.length,expected.n);
}
