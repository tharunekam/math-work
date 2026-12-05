import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {coordinates} from '../conditional-39/native-host-check/marked-635162/project-eight-bare-exteriors.mjs';
export function findAmbientObstruction(A,signs,limit=1,allSeeds=false){
  const D=new Int16Array(2187).fill(-1);for(const [d,t] of signs)D[d]=t;
  const {plus,minus,rep,neg,axis}=A,joins=new Int16Array(2187*2187).fill(-1),signedAxes=[];
  for(const [d,t] of signs){signedAxes.push(d,neg[d]);for(let x=0;x<2187;x++){
    const y=plus(x,d),z=minus(t,plus(x,y));joins[2187*x+y]=z;joins[2187*y+x]=z;
  }}
  signedAxes.sort((a,b)=>a-b);const raw=allSeeds?Array.from({length:2186},(_,i)=>i+1):signedAxes;
  const pts=new Uint16Array(28),inside=new Uint32Array(2187),witnesses=[];
  let examined=0,attempt=0;const histogram={};
  for(let ai=0;ai<raw.length;ai++)for(let bi=0;bi<ai;bi++){
    const a=raw[ai],b=raw[bi];attempt++;
    if(a===b||joins[a]===b)continue;
    examined++;
    const mark=attempt;pts.set([0,a,b]);inside[0]=inside[a]=inside[b]=mark;
    let n=3,open=false;
    for(let i=1;i<n&&n<28;i++)for(let j=0;j<i&&n<28;j++){
      const z=joins[pts[i]*2187+pts[j]];
      if(z<0){open=true;continue;}if(inside[z]!==mark){inside[z]=mark;pts[n++]=z;}
    }
    histogram[n]=(histogram[n]||0)+1;
    if(n===28||n>3&&!open&&n<27){
      const seed=[0,a,b],q=seed.slice(),seen=new Set(q),steps=[];
      for(let i=1;i<q.length&&q.length<28;i++)for(let j=0;j<i&&q.length<28;j++){
        const x=q[i],y=q[j],z=joins[x*2187+y];
        if(z>=0&&!seen.has(z)){seen.add(z);q.push(z);steps.push([x,y,axis(x,y),D[axis(x,y)],z]);}
      }
      witnesses.push({seed,reason:n===28?'above-27':'proper-completely-closed',points:q,joins:steps});
      if(witnesses.length>=limit)return {examined,histogram,witnesses};
    }
  }
  return {examined,histogram,witnesses};
}
export function replayAmbientWitness(A,signs,w) {
  const D=new Map(signs),seen=new Set(w.seed);
  if(w.seed.length!==3||seen.size!==3)throw Error('invalid seed');
  const {axis,plus,minus}=A;
  for(const [a,b,d,t,z] of w.joins){
    if(a===b||!seen.has(a)||!seen.has(b)||axis(a,b)!==d||D.get(d)!==t||minus(t,plus(a,b))!==z||seen.has(z))throw Error('invalid forced ambient join');
    seen.add(z);
  }
  if(w.points.length!==seen.size||w.points.some(x=>!seen.has(x))||new Set(w.points).size!==seen.size)throw Error('incorrect final point set');
  if(w.reason==='above-27'){if(seen.size!==28)throw Error('capacity was not exceeded');}
  else if(w.reason==='proper-completely-closed'){
    if(seen.size<=3||seen.size>=27)throw Error('incorrect proper size');
    for(const a of seen)for(const b of seen)if(a<b){const t=D.get(axis(a,b));if(t===undefined||!seen.has(minus(t,plus(a,b))))throw Error('set is not closed');}
  }else throw Error('unknown conclusion');
  return {seed:w.seed,hull_size:seen.size,signed_steps:w.joins.length,reason:w.reason};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [wave,existing]=process.argv.slice(2),tree=JSON.parse(readFileSync(wave)),A=coordinates();
  if(existing){const receipt=JSON.parse(readFileSync(existing));console.log(JSON.stringify(receipt.cases.map(r=>replayAmbientWitness(A,tree.candidates[r.local_candidate].signs,r.witness))));}
  else console.log(JSON.stringify(tree.candidates.map(r=>findAmbientObstruction(A,r.signs))));
}
