import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync,deflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
import {coordinates,originalSigns} from './project-eight-bare-exteriors.mjs';
const study='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
const scope=study+'/nonvector-plane-1/conditional-39/native-host-check/marked-635162';
const read=p=>JSON.parse(readFileSync(p));
const hash=b=>createHash('sha256').update(b).digest('hex');
export function spreadExteriors(fs,base,absolute,signs,A,seeds,budget=Infinity){
  const N=2187,positive=fs.map(xs=>new Set(xs)),pairs=Array.from({length:N},()=>[]);
  for(let g=0;g<fs.length;g++)for(const y of fs[g])for(const z of fs[g])if(y!==z)pairs[A.minus(z,y)].push(g*N+y);
  const fresh=[],byKey=new Set(),seedKeys=new Set(seeds),distinct=new Set(),forced=new Map(),kinds={};
  let contradiction=null,scan=0;
  function push(k,reason){
    if(base[k]===1){contradiction=['positive-conflict',k,reason];return;}
    if(base[k]===2||byKey.has(k))return;
    byKey.add(k);fresh.push([k,reason]);kinds[reason[0]]=(kinds[reason[0]]||0)+1;
  }
  for(const k of seeds){if(base[k]!==0)throw Error('Seed already classified');push(k,['seed']);}
  function legal(d,t){
    if(t===d||t===A.neg[d]||t&&signs.get(A.rep[t])===0)return false;
    for(const c of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){
      const k=N*c+t;
      if(signs.has(c)&&signs.get(c)!==t||absolute[k>>3]>>(k&7)&1)return false;
    }
    return true;
  }
  while(scan<fresh.length && scan<budget && !contradiction){
    const parent=fresh[scan++][0],f=Math.floor(parent/N),x=parent%N,F=fs[f],tags=new Map();
    for(const a of F){
      const d=A.axis(x,a),t=signs.get(d);
      if(t!==undefined)push(f*N+A.minus(t,A.plus(a,x)),['known-line',parent,a,d,t]);
      for(const v of pairs[A.minus(a,x)]){
        const g=Math.floor(v/N),y=v%N,s=A.minus(x,y),key=g*N+s;
        tags.set(key,(tags.get(key)||0)+1);
      }
    }
    for(const [key,hits] of tags){
      if(hits<2)continue;
      const g=Math.floor(key/N),s=key%N;
      // Numeric key remains below 2^53.
      const dkey=(f*fs.length+g)*N+s;
      if(distinct.has(dkey))continue;
      distinct.add(dkey);
      const P=fs[g].map(z=>A.plus(z,s)),J=P.filter(a=>positive[f].has(a));
      if(J.length!==hits||!P.includes(x))throw Error('Inconsistent plane intersection index.');
      if(J.length>3){contradiction=['four-common',parent,g,s,J];break;}
      const [a,b]=J,d=A.axis(a,b),sum=A.plus(a,b);
      if(J.length===3){
        const t=A.plus(sum,J[2]);
        if(!legal(d,t)){contradiction=['noncollinear-common',parent,g,s,J,d,t];break;}
        const v=forced.get(d);if(v&&v[0]!==t){contradiction=['contradictory-line',parent,g,s,J,v];break;}
        forced.set(d,[t,parent,g,s,J]);
      }
      for(const z of P){if(!positive[f].has(z)&&(J.length===3||!legal(d,A.plus(sum,z))))push(f*N+z,['distinct-left',parent,g,s,J]);}
      for(const z of F){if(!P.includes(z)&&(J.length===3||!legal(d,A.plus(sum,z))))push(g*N+A.minus(z,s),['distinct-right',parent,g,s,J]);}
    }
  }
  return {scanned:scan,remaining_queue:fresh.length-scan,distinct_translates:distinct.size,contradiction,counts:kinds,
    new_physical_exteriors:fresh,compulsory_signed_values:[...forced].map(([d,row])=>[d,...row]),ambient_solution:false};
}
export function evaluateClass() {
  const base=Buffer.alloc(3481*2187);
  for(const i of [0,1150,2300,3450]){
    const r=read(study+'/short-domain/bare-physical-flags-'+i+'.json'),v=inflateSync(Buffer.from(r.flags_zlib_base64,'base64'));
    if(r.plane_start!==i||v.length!==r.planes*2187||hash(v)!==r.sha256)throw Error('Invalid physical range');
    v.copy(base,2187*i);
  }
  if(hash(base)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('Invalid bare physical flags');
  const fs=Array.from({length:3481},(_,f)=>{const xs=[];for(let x=0;x<2187;x++)if(base[f*2187+x]===1)xs.push(x);return xs;});
  const A=coordinates();
  const src=read(study+'/global-vector-hosts/absolute-signed-635324.json'),mask=inflateSync(Buffer.from(src.bitmask_zlib_base64,'base64'));
  if(hash(mask)!=='f29670cbc05f87797e45dc14cba4ad06d1f2f422d969527e2504729378f2edfb')throw Error('Wrong signed parent');
  const init=read(study+'/nonvector-plane-1/conditional-39/signed-input-39.json'),signs=originalSigns(init.catalogue,A);
  const seeds=read(scope+'/eight-bare-exterior-consequences.json').proofs.map(x=>2*2187+x.canonical_fragment_2_offset);
  const spread=spreadExteriors(fs,base,mask,signs,A,seeds);
  if(spread.contradiction||spread.remaining_queue)throw Error('Unresolved physical propagation.');
  const labels=spread.new_physical_exteriors.map(([k])=>k).sort((a,b)=>a-b);
  const eligible=new Map();
  let scan=0,skip=0;
  for(const i of labels){
    const f=Math.floor(i/2187),x=i%2187,points=fs[f];
    for(let h=1;h<points.length;h++)for(let j=0;j<h;j++){
      scan++;
      const p=points[h],q=points[j],d=A.axis(p,q),t=A.plus(x,A.plus(p,q));
      const axes=[...new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])].sort((a,b)=>a-b);
      if(axes.some(z=>signs.has(z)&&signs.get(z)!==t)||t&&signs.get(A.rep[t])===0){skip++;continue;}
      const key=axes.join()+','+t;
      if(!eligible.has(key))eligible.set(key,{axes,t,witness:[f,p,q,x,d]});
    }
  }
  const delta=Buffer.alloc(mask.length),newbits=[];
  let overlap=0,increment=0;
  for(const row of eligible.values()){
    const fresh=[];
    for(const d of row.axes){const k=d*2187+row.t,flag=1<<(k&7);if(mask[k>>3]&flag){overlap++;continue;}
      delta[k>>3]|=flag;mask[k>>3]|=flag;increment++;fresh.push(d);}
    if(fresh.length)newbits.push({...row,new_axes:fresh});
  }
  return {spread,labels,mask,projection:{scan,skip,eligible:eligible.size,overlap,fresh_orbits:newbits.length,increment,
    delta_sha:hash(delta),union_sha:hash(mask),old:635324,new:635324+increment,newbits}};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [prefix,labelsPath]=process.argv.slice(2);
  if(!prefix)throw Error('Expected OUTPUT_PREFIX [INDEPENDENT_LABELS.bin]');
  const {spread,labels,mask,projection}=evaluateClass();
  if(labelsPath){
    const b=readFileSync(labelsPath);
    if(hash(b)!=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981')throw Error('Wrong independent class file');
    const rec=[];for(let i=0;i<3481*2187;i++)if(b.readUInt32LE(4*i)===4586)rec.push(i);
    if(JSON.stringify(rec)!==JSON.stringify(labels))throw Error('Class members differ between algorithms.');
  }
  writeFileSync(prefix+'-incidence.json',JSON.stringify(spread)+'\n');
  writeFileSync(prefix+'-projection.json',JSON.stringify(projection,null,2)+'\n');
  writeFileSync(prefix+'-mask.zlib',deflateSync(mask,{level:9}));
  console.log(JSON.stringify({physical:labels.length,signedDelta:projection.increment,absolute:projection.new,sha256:projection.union_sha}));
}
