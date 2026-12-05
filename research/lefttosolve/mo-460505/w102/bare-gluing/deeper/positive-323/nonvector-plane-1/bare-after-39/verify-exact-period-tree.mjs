import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {replayAmbientWitness} from './ambient-generation.mjs';
import {verifyFullPlaneTrace} from './verify-full-plane-intersections.mjs';
export function deriveLocalSigns(A,P,initial,path,mask) {
  const {axis,plus,minus,rep,neg}=A,S=new Set(P),pairs=new Map();
  for(let j=0;j<P.length;j++)for(let i=0;i<j;i++){const d=axis(P[j],P[i]);if(!pairs.has(d))pairs.set(d,[]);pairs.get(d).push([P[i],P[j]]);}
  const D=new Map(),short=new Set(),long=new Set(),units=[];
  function failure(d,t){
    if(d===0||t===d||t===neg[d])return 'degenerate';
    if(t===0&&long.has(d)||t!==0&&short.has(rep[t]))return 'short-long collision';
    if(!t&&!short.has(d))for(const q of short)if(short.has(rep[plus(d,q)])||short.has(rep[minus(d,q)]))return 'short cap secant';
    for(const e of [d,rep[plus(d,t)],rep[minus(d,t)]]){
      const k=e*2187+t;
      if(mask[k>>3]&(1<<(k&7)))return 'forbidden cell';
      if(D.has(e)&&D.get(e)!==t)return 'two assigned values';
    }
    return null;
  }
  function accept(d,t){if(failure(d,t))return false;for(const e of [d,rep[plus(d,t)],rep[minus(d,t)]]){D.set(e,t);if(t)long.add(e);else short.add(e);}if(t)long.add(rep[t]);return true;}
  for(const [d,t] of [...initial,...path])if(!accept(d,t))return {dead:true,units,D};
  const raw=new Map();
  for(const [d,ms] of pairs){const x=plus(ms[0][0],ms[0][1]);const opts=[...new Set(P.map(p=>plus(x,p)))];raw.set(d,opts.filter(t=>ms.every(([a,b])=>S.has(minus(t,plus(a,b))))));}
  let change=true;while(change){
    change=false;
    for(const d of [...raw.keys()].sort((a,b)=>a-b)){
      const base=raw.get(d);
      if(D.has(d)){if(!base.includes(D.get(d)))return {dead:true,units,D};continue;}
      const domain=base.filter(t=>!failure(d,t));
      if(!domain.length)return {dead:true,units,D};
      if(domain.length===1){units.push([d,domain[0]]);if(!accept(d,domain[0]))throw Error('unit inconsistency');change=true;}
    }
  }
  const domains=new Map();
  for(const [d,b] of raw)domains.set(d,D.has(d)?[D.get(d)]:b.filter(t=>!failure(d,t)).sort((a,b)=>a-b));
  return {dead:false,units,D,domains};
}
export function verifyExactTree(A,original,model,first,mask,tree,derive,checkBare,checkGluing){
  const obligations=new Set(['[]']),counts={split:0,ambient:0,intersection:0,local:0,constructive:0};
  const ids=p=>JSON.stringify(p),sameSet=(a,b)=>a.length===b.length&&a.every(e=>b.includes(e))&&new Set(a).size===a.length;
  for(const r of tree.nodes){
    const [path,kind]=r,k=ids(path);if(!obligations.delete(k))throw Error('missing/repeated branch in completeness proof');
    const state=derive(A,model.points,original,[[model.period,0],...path],mask);
    if(kind==='SPLIT'){
      if(state.dead||!sameSet(state.domains.get(r[2])||[],r[3]))throw Error('split omits a possible signed value');
      for(const t of r[3])obligations.add(ids([...path,[r[2],t]]));counts.split++;continue;
    }
    if(kind==='OPEN'){if(state.dead)throw Error('falsely open inconsistent branch');counts.constructive++;continue;}
    if(kind!=='EXCLUDED')throw Error('unknown leaf type');
    const [reason,p]=r[2];
    if(reason==='ambient-hull'){if(state.dead)throw Error('unexpected local inconsistency');checkBare(A,[...state.D],p);counts.ambient++;}
    else if(reason==='ambient-plane-intersection'){if(state.dead)throw Error('unexpected local inconsistency');checkGluing(A,[...state.D],[first,model.points],mask,p);counts.intersection++;}
    else{if(!state.dead)throw Error('local assignment still possible');counts.local++;}
  }
  if(!sameSet([...obligations],tree.pending.map(ids)))throw Error('unaccounted frontier');
  return {period:model.period,counts,open:tree.open.length,pending:obligations.size,fully_excluded:!obligations.size&&!tree.open.length};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [census,receipt]=process.argv.slice(2),c=prepare(),t=JSON.parse(readFileSync(receipt));
 const m=JSON.parse(readFileSync(census)).survivors.find(x=>x.period===t.period),mask=Buffer.from(c.absolute);
 for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
 console.log(JSON.stringify(verifyExactTree(c.A,c.initial,m,c.fragments[0][1],mask,t,deriveLocalSigns,replayAmbientWitness,verifyFullPlaneTrace)));
}
