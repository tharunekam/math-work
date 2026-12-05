import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {loadCombinedInputs,combinedPeriodicSearch} from './combined-periodic-search.mjs';
import {deriveLocalSigns} from './verify-exact-period-tree.mjs';
import {replayAmbientWitness} from './ambient-generation.mjs';
export function independentHostDomain(A,initial,model,rowsFile){
  const {plus,minus,axis,rep}=A,N=2187,hosts=rowsFile.hosts.map(([sp,sign])=>({space:new Set(sp),sign:new Set(sign)}));
  const labels=[...new Set(hosts.flatMap(h=>[...h.sign]))].sort((a,b)=>a-b),n=labels.length,index=new Map(labels.map((l,i)=>[l,i]));
  const physical=labels.map(l=>{const d=Math.floor(l/N),t=l%N,sides=[d,rep[plus(d,t)],rep[minus(d,t)]];return {l,d,t,axes:sides,U:new Set([...sides,rep[t]])};});
  const nativeBy=new Map(labels.map(l=>[l,[]]));hosts.forEach((h,i)=>{for(const l of h.sign)nativeBy.get(l).push(i);});
  const known=new Set();for(const [d,t] of initial)if(t)known.add(N*Math.min(d,rep[plus(d,t)],rep[minus(d,t)])+t);
  const col=new Map();for(let i=1;i<27;i++)for(let j=0;j<i;j++){const d=axis(model.points[i],model.points[j]);if(d!==model.period)col.set(d,[]);}
  for(const r of physical)for(const d of r.axes)if(col.has(d))col.get(d).push(index.get(r.l));
  const bad=physical.map((r,i)=>Uint8Array.from(physical,(s,j)=>{
    if(i===j)return 0;if(r.axes.some(d=>s.axes.includes(d)))return 1;
    if(![...r.U].some(d=>s.U.has(d)))return 0;
    return nativeBy.get(r.l).some(h=>hosts[h].sign.has(s.l))?0:1;
  }));
  const touched=hosts.map(h=>{const absence=[];for(const r of physical)if(!h.sign.has(r.l)&&[...r.U].some(q=>h.space.has(q)))absence.push(index.get(r.l));return absence;});
  const ins=hosts.map(h=>[...h.sign].map(l=>index.get(l))),by=labels.map(l=>nativeBy.get(l));
  function propagate(must,omit){
    const D=new Int8Array(n),dead=()=>({dead:true});for(const l of omit)if(index.has(l))D[index.get(l)]=-1;
    for(const l of [...known,...must]){const j=index.get(l);if(j===undefined||D[j]===-1)return dead();D[j]=1;}
    let size=-1;
    for(;;){
      const old=D.reduce((a,b)=>a+(b!==0),0);if(old===size)break;size=old;
      for(let i=0;i<n;i++)if(D[i]===1){for(let j=0;j<n;j++)if(bad[i][j]){if(D[j]===1)return dead();D[j]=-1;}}
      const viable=ins.map((sign,h)=>!sign.some(i=>D[i]===-1)&&!touched[h].some(i=>D[i]===1));
      for(let i=n-1;i>=0;i--)if(D[i]>=0){
        const H=by[i].filter(h=>viable[h]);if(!H.length){if(D[i]===1)return dead();D[i]=-1;continue;}
        if(D[i]===1)for(const j of ins[H[0]])if(H.every(h=>ins[h].includes(j))){if(D[j]===-1)return dead();D[j]=1;}
      }
      for(const possible of col.values()){
        const opts=possible.filter(j=>D[j]>=0);if(!opts.length)return dead();if(opts.length===1)D[opts[0]]=1;
        for(let i=0;i<n;i++)if(D[i]>=0&&!opts.some(j=>!bad[i][j])){if(D[i]===1)return dead();D[i]=-1;}
      }
    }
    return {fixed:labels.filter((_,i)=>D[i]===1),absent:labels.filter((_,i)=>D[i]===-1)};
  }
  return {row:physical,labels,propagate};
}
export function verifyCombined(A,orig,m,mask,hc,bank,t,derive,ambient,search){
 const z=search({A,original:orig,derive,probe:()=>({witnesses:[]})},m,mask,hc,bank,null,0),active=new Set(['[]']);let branches=0,cl=0,capacity=0,opens=0;
 for(const r of t.nodes){
   const [path,kind]=r,k=JSON.stringify(path);if(!active.delete(k))throw Error('duplicate or unreachable branch');
   const s=z.replay(path,true);
   if(kind==='SPLIT'){
     if(s.dead)throw Error('historical split not independently reproduced');const d=r[2],vs=r[3],options=s.domains.get(d)||[];
     if(vs.length!==options.length||new Set(vs).size!==vs.length||options.some(v=>!vs.includes(v)))throw Error('missing signed alternative');
     for(const v of vs)active.add(JSON.stringify([...path,[d,v]]));branches++;
   }else if(kind==='EXCLUDED'){
     if(r[2][0]==='ambient hull'){if(s.dead)throw Error('inconsistent ambient leaf');ambient(A,s.fixed,r[2][1]);capacity++;}
     else {if(!s.dead)throw Error('no independent local contradiction');cl++;}
   }else if(kind==='OPEN'){if(s.dead)throw Error('falsely positive');opens++;}
   else throw Error('unknown tree edge');
 }
 if(t.pending.length!==active.size||t.pending.some(p=>!active.has(JSON.stringify(p))))throw Error('unresolved frontier mismatch');
 return {period:m.period,branches,ambient_hulls:capacity,local_or_vector_or_clauses:cl,open:opens,pending:active.size,fully_excluded:!opens&&!active.size};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [ledger,roster,manifest,tree]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p)),x=loadCombinedInputs(ledger,roster,manifest),t=read(tree);
 if(JSON.stringify(t.hashes)!==JSON.stringify(x.hashes))throw Error('Wrong proof inputs');const {e,m,mask,clauses}=x;
 const hc=independentHostDomain(e.A,e.orig,m,read(roster));console.log(JSON.stringify(verifyCombined(e.A,e.orig,m,mask,hc,clauses,t,deriveLocalSigns,replayAmbientWitness,combinedPeriodicSearch)));
}
