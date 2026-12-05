import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {closeWithFullPlanes} from './propagate-full-plane-intersections.mjs';
export function periodExactSearch(A,initial,model,mask,knownPlane,opts){
  const {plus,minus,axis,rep,neg}=A,N=2187,P=model.points,inside=new Set(P);
  const groups=new Map();
  for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){
    const d=axis(P[i],P[j]),m=plus(P[i],P[j]);if(!groups.has(d))groups.set(d,[]);groups.get(d).push(m);
  }
  const raw=[];
  for(const [d,ms] of groups){
    const options=P.map(z=>plus(ms[0],z)).filter(t=>t!==d&&t!==neg[d]&&ms.every(m=>inside.has(minus(t,m))));
    raw.push([d,options]);
  }
  raw.sort((a,b)=>a[0]-b[0]);
  const prov=opts.previous,nodes=prov?prov.nodes.slice():[],pending=prov?prov.pending.slice():[[]],open=prov?prov.open.slice():[],cache=new Map();
  function visit(path){
    const state=new Int16Array(N).fill(-1),holes=new Uint8Array(N),shorts=new Set();
    function legal(d,t){
      if(t===d||t===neg[d]||t&&state[rep[t]]===0||!t&&holes[d])return false;
      if(!t&&!shorts.has(d)){for(const a of shorts)if(shorts.has(rep[plus(d,a)])||shorts.has(rep[minus(d,a)]))return false;}
      for(const e of [d,rep[plus(d,t)],rep[minus(d,t)]]){
        const k=e*N+t;if(state[e]>=0&&state[e]!==t||mask[k>>3]>>(k&7)&1)return false;
      }
      return true;
    }
    function set(d,t){if(!legal(d,t))return false;for(const e of [d,rep[plus(d,t)],rep[minus(d,t)]]){state[e]=t;if(t)holes[e]=1;else shorts.add(e);}if(t)holes[rep[t]]=1;return true;}
    for(const [d,t] of [...initial,[model.period,0],...path])if(!set(d,t))return {dead:['incompatible-assignment',d,t]};
    let best=null,rounds=0;
    for(;;){
      let changed=false;best=null;
      for(const [d,base] of raw){
        if(state[d]>=0){if(!base.includes(state[d]))return {dead:['assigned-axis-leaves-model',d,state[d]]};continue;}
        const opts=base.filter(t=>legal(d,t));
        if(!opts.length)return {dead:['empty-local-axis',d]};
        if(opts.length===1){if(!set(d,opts[0]))throw Error('unit changed unexpectedly');changed=true;continue;}
        if(!best||opts.length<best[1].length)best=[d,opts];
      }
      if(!changed)break;if(++rounds>110)throw Error('nonconvergent local units');
    }
    const signs=Array.from(state).map((t,d)=>[d,t]).filter(p=>p[1]>=0);
    const a=opts.quick(A,signs,1);if(a.witnesses.length)return {dead:['ambient-hull',a.witnesses[0]]};
    if(opts.full){
      const b=opts.full(A,signs,[knownPlane,P],mask,1);
      if(b.terminal)return {dead:['ambient-plane-intersection',b]};
    }
    if(!best)return {open:signs};
    return {best};
  }
  for(let n=0;n<opts.budget&&pending.length;n++){
    const path=pending.pop(),r=visit(path);
    if(r.dead)nodes.push([path,'EXCLUDED',r.dead]);
    else if(r.best){const [d,domain]=r.best;nodes.push([path,'SPLIT',d,domain]);for(let i=domain.length-1;i>=0;i--)pending.push([...path,[d,domain[i]]]);}
    else {nodes.push([path,'OPEN']);open.push({path,signs:r.open});}
  }
  return {period:model.period,nodes,pending,open,status:pending.length?'PENDING':open.length?'CONSTRUCTIVE_CANDIDATES':'EXCLUDED'};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [censusPath,d,limit,out,prior]=process.argv.slice(2),c=prepare();
 const m=JSON.parse(readFileSync(censusPath)).survivors.find(r=>r.period===Number(d)),budget=Number(limit);
 if(!m||!out||!Number.isSafeInteger(budget)||budget<1)throw Error('Expected CENSUS PERIOD NODE_BUDGET OUTPUT [PRIOR]');
 const mask=Buffer.from(c.absolute);for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
 const previous=prior?JSON.parse(readFileSync(prior)):null;if(previous&&previous.period!==m.period)throw Error('Wrong prior period');
 const seeds=(previous?.nodes||[]).filter(r=>r[1]==='EXCLUDED'&&r[2][0]==='ambient-hull').map(r=>r[2][1].seed);
 const quick=makeAmbientProbe(findAmbientObstruction,seeds);
 const z=periodExactSearch(c.A,c.initial,m,mask,c.fragments[0][1],{quick,full:process.env.FULL_GLUING==='1'?closeWithFullPlanes:null,previous,budget});writeFileSync(out,JSON.stringify(z)+'\n');
 console.log(JSON.stringify({period:m.period,nodes:z.nodes.length,pending:z.pending.length,open:z.open.length,status:z.status}));
}
