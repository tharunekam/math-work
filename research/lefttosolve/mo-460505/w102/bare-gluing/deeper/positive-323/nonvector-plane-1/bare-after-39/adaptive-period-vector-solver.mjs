import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function buildPeriodicHostCSP(A,initial,model,roster){
  const N=2187,{axis,plus,minus,rep}=A,labels=[...new Set(roster.hosts.flatMap(h=>h[1]))].sort((a,b)=>a-b),idx=new Map(labels.map((l,i)=>[l,i]));
  const row=labels.map(l=>{const d=Math.floor(l/N),t=l%N,axes=[d,rep[plus(d,t)],rep[minus(d,t)]],hole=rep[t];return {l,d,t,axes,hole,U:[...axes,hole]};});
  const base=new Set();for(const [d,t] of initial)if(t){const x=N*Math.min(d,rep[plus(d,t)],rep[minus(d,t)])+t;base.add(idx.has(x)?idx.get(x):-1);}
  if(base.has(-1))return {terminal:'bare native support unavailable'};
  const nd=row.length,axisRows=Array.from({length:N},()=>[]),dirRows=Array.from({length:N},()=>[]),byRow=Array.from({length:nd},()=>[]),partner=Array.from({length:nd},()=>new Set());
  for(let i=0;i<nd;i++){for(const d of row[i].axes)axisRows[d].push(i);for(const d of row[i].U)dirRows[d].push(i);}
  const hosts=roster.hosts.map(([space,cells],h)=>{
    const co=cells.map(c=>idx.get(c)),coSet=new Set(co),blocked=new Set();
    for(const i of co){byRow[i].push(h);for(const j of co)partner[i].add(j);}
    for(const d of space)for(const i of dirRows[d])if(!coSet.has(i))blocked.add(i);
    return {space,co,blocked:[...blocked]};
  });
  const cols=new Set();for(let i=1;i<model.points.length;i++)for(let j=0;j<i;j++){const d=axis(model.points[i],model.points[j]);if(d!==model.period)cols.add(d);}
  const binary=row.map((r,i)=>Uint8Array.from(row,(s,j)=>{
    if(i===j)return 1;if(r.hole===s.hole||r.axes.some(d=>s.axes.includes(d)))return 0;
    if(r.U.some(d=>s.U.includes(d)))return partner[i].has(j)?1:0;
    return 1;
  }));
  const seed=[...base];
  function propagate(chosen=[],banned=[]){
    const state=new Int8Array(nd),processed=new Uint8Array(nd),badHost=new Uint8Array(hosts.length);
    let err=null,changed=0;
    function set(i,val){if(state[i]&&state[i]!==val){err=['opposite-literals',labels[i]];return;}if(!state[i]){state[i]=val;changed++;}}
    for(const i of seed)set(i,1);for(const l of chosen){if(!idx.has(l))return {dead:['unknown orbit',l]};set(idx.get(l),1);}for(const l of banned)if(idx.has(l))set(idx.get(l),-1);
    for(let loop=0;!err;loop++){
      changed=0;
      for(let i=0;i<nd;i++)if(state[i]===1&&!processed[i]){processed[i]=1;for(let j=0;j<nd&&!err;j++)if(!binary[i][j])set(j,-1);}
      if(err)break;
      for(const d of cols){
        const possible=axisRows[d].filter(i=>state[i]>=0);
        if(!possible.length){err=['no signed orbit on required local axis',d];break;}
        if(possible.length===1)set(possible[0],1);
      }
      if(err)break;
      for(let h=0;h<hosts.length;h++)if(!badHost[h]){
        const H=hosts[h];if(H.co.some(i=>state[i]===-1)||H.blocked.some(i=>state[i]===1))badHost[h]=1;
      }
      for(let i=0;i<nd&&!err;i++)if(state[i]>=0){
        const hs=byRow[i].filter(h=>!badHost[h]);if(!hs.length){set(i,-1);continue;}
        if(state[i]===1)for(const j of hosts[hs[0]].co)if(hs.every(h=>hosts[h].co.includes(j)))set(j,1);
      }
      if(err)break;
      for(const d of cols){
        const ps=axisRows[d].filter(i=>state[i]>=0);if(!ps.length){err=['empty native intersection domain',d];break;}
        for(let i=0;i<nd&&!err;i++)if(state[i]===0&&!ps.some(j=>binary[i][j]))set(i,-1);
      }
      if(!changed)break;if(loop>2*nd)throw Error('failed propagation');
    }
    if(err)return {dead:err};
    const fixed=[],absent=[];for(let i=0;i<nd;i++){if(state[i]===1)fixed.push(labels[i]);else if(state[i]===-1)absent.push(labels[i]);}
    let split=null;for(const d of cols){const options=axisRows[d].filter(i=>state[i]>=0);if(options.length>1&&(!split||options.length<split[1].length))split=[d,options.map(i=>labels[i])];}
    return {fixed,absent,split,valid_hosts:hosts.length-badHost.reduce((a,b)=>a+b,0)};
  }
  return {row,labels,base:seed.map(i=>labels[i]),hosts,propagate};
}
export function ambientLearning(A,original,model,hc,previous=null){
  const initial=new Map(original),N=2187,seeds=new Set([9*N+6,6*N+5,6*N+4,15*N+4,9*N+7,16*N+3,16*N+5,15*N+10]),clauses=[],keys=new Set();const {plus,minus,rep,neg,axis}=A;
  function install(row){const k=row.cells.join();if(!keys.has(k)){keys.add(k);clauses.push(row);}seeds.add(N*row.witness.seed[1]+row.witness.seed[2]);}
  for(const r of previous?.learned||[])install(r);
  function signMap(fixed){const D=new Map(initial);D.set(model.period,0);for(const l of fixed){const d=Math.floor(l/N),t=l%N;for(const x of [d,rep[plus(d,t)],rep[minus(d,t)]])D.set(x,t);}return D;}
  function witness(D,onlySeeds=false){
    const S=new Int16Array(N).fill(-1);for(const [d,t] of D)S[d]=t;
    const buf=new Int16Array(28),mark=new Int32Array(N);let it=0;
    function test(a,b){
      ++it;buf[0]=0;buf[1]=a;buf[2]=b;mark[0]=mark[a]=mark[b]=it;let n=3;
      for(let i=1;i<n&&n<28;i++)for(let j=0;j<i&&n<28;j++){
        const x=buf[i],y=buf[j],t=S[axis(x,y)];if(t<0)continue;
        const z=minus(t,plus(x,y));if(mark[z]!==it){mark[z]=it;buf[n++]=z;}
      }
      if(n!==28)return null;
      const points=[0,a,b],inside=new Set(points),joins=[];
      for(let i=1;i<points.length&&points.length<28;i++)for(let j=0;j<i&&points.length<28;j++){
        const x=points[i],y=points[j],d=axis(x,y),t=S[d];if(t<0)continue;const z=minus(t,plus(x,y));if(!inside.has(z)){inside.add(z);points.push(z);joins.push([x,y,d,t,z]);}
      }
      return {seed:[0,a,b],reason:'above-27',points,joins};
    }
    for(const k of seeds){const z=test(Math.floor(k/N),k%N);if(z)return z;}
    if(onlySeeds)return null;
    const all=[];for(const [d] of D)all.push(d,neg[d]);all.sort((a,b)=>a-b);
    for(let i=1;i<all.length;i++)for(let j=0;j<i;j++){const a=all[i],b=all[j];if(minus(S[rep[a]],a)===b)continue;const z=test(a,b);if(z)return z;}
    return null;
  }
  function clause(w){
    const cells=new Set();for(const [x,y,d,t,z] of w.joins)if(!initial.has(d)){const a=Math.min(d,rep[plus(d,t)],rep[minus(d,t)]);cells.add(a*N+t);}
    return {cells:[...cells].sort((a,b)=>a-b),witness:w};
  }
  function node(path,extra=[],onlySeeds=false){
    const banned=new Set(extra);
    for(let loops=0;loops<1000;loops++){
      const physical=hc.propagate(path,[...banned]);if(physical.dead)return {dead:['host-completion',physical.dead]};
      const F=new Set(physical.fixed);F.add(model.period*N);
      let change=false;
      for(const c of clauses){
        const open=c.cells.filter(l=>!F.has(l));
        if(!open.length)return {dead:['learned-28',c.cells]};
        if(open.length===1&&!banned.has(open[0])){banned.add(open[0]);change=true;}
      }
      if(change)continue;
      const w=witness(signMap(physical.fixed),onlySeeds);
      if(w){const r=clause(w);install(r);return {dead:['learned-28',r.cells]};}
      return {split:physical.split,positive:physical.fixed,banned:[...banned]};
    }
    throw Error('nonconvergent learned clauses');
  }
  function search(budget){const nodes=previous?previous.nodes.slice():[],pending=previous?previous.pending.slice():[[]],open=previous?previous.open.slice():[];
    for(let n=0;n<budget&&pending.length;n++){
      const path=pending.pop(),z=node(path);
      if(z.dead)nodes.push([path,'EXCLUDED',z.dead]);else if(z.split){nodes.push([path,'SPLIT',...z.split]);for(let j=z.split[1].length-1;j>=0;j--)pending.push([...path,z.split[1][j]]);}
      else {nodes.push([path,'OPEN']);open.push({path,active:z.positive});}
    }
    return {period:model.period,learned:clauses,nodes,pending,open,status:pending.length?'PENDING':open.length?'OPEN':'EXCLUDED'};
  }
  return {search,node,witness,signMap,clause,install,clauses};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [hostFile,budget,out,prev]=process.argv.slice(2),r=JSON.parse(readFileSync(hostFile)),e=literalSpecimen323(),m=e.models.find(p=>p.period===r.period),limit=Number(budget);
 if(!m||!out||!Number.isSafeInteger(limit)||limit<1)throw Error('Expected ROSTER NODE_BUDGET OUTPUT [PRIOR]');
 if(createHash('sha256').update(JSON.stringify(r.hosts)).digest('hex')!==r.all_host_sha256)throw Error('Host roster integrity');
 const hc=buildPeriodicHostCSP(e.A,e.orig,m,r),old=prev?JSON.parse(readFileSync(prev)):null;
 if(old&&(old.period!==r.period||old.all_host_sha256!==r.all_host_sha256))throw Error('Wrong continuation');
 const result=ambientLearning(e.A,e.orig,m,hc,old).search(limit);
 result.all_host_sha256=r.all_host_sha256;writeFileSync(out,JSON.stringify(result)+'\n');
 console.log(JSON.stringify({period:r.period,status:result.status,nodes:result.nodes.length,pending:result.pending.length,learned:result.learned.length}));
}
