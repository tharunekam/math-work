import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {nativeRows} from '../conditional-39/native-host-check/marked-62/census-native-marked-62.mjs';
export function nativeFamilySearch(input, prior=null) {
  const {A,mask,all,first,second,signs,budget}=input;
  const {plus,minus,neg,rep,axis}=A,N=2187;
  function assert(ok,msg){if(!ok)throw Error(msg);}
  function sides(a,b){return [rep[plus(a,b)],rep[minus(a,b)]];}
  function markPair(blocked,a,b){for(const e of sides(a,b))blocked[e]=1;}
  const initial={signed:new Int16Array(N).fill(-1),holes:new Uint8Array(N),short:[],blocked:new Uint8Array(N),owners:new Map(),hostCount:0};
  for(const [d,t] of signs){initial.signed[d]=t;if(t)initial.holes[rep[t]]=1;else initial.short.push(d);}
  for(const a of initial.short)for(const b of initial.short)if(a<b)markPair(initial.blocked,a,b);
  assert(initial.short.every(d=>!initial.blocked[d]&&!initial.holes[d]),'local model already violates the global cap');
  const localPairs=[first,second].map(points=>{
    const byAxis=Array.from({length:N},()=>[]);
    for(let i=1;i<points.length;i++)for(let j=0;j<i;j++)byAxis[axis(points[i],points[j])].push([i,j]);
    return byAxis;
  });
  const geom=new Map(),idx=new Map(),initialCounts=[],cleanCounts=[];
  function meets(space){
    const key=space.join();
    if(!geom.has(key)){
      let ok=true;
      for(const pairs of localPairs){
        const degree=new Uint8Array(27);
        for(const d of space)for(const [a,b] of pairs[d])if(++degree[a]>=3||++degree[b]>=3)ok=false;
      }
      geom.set(key,ok);
    }
    return geom.get(key);
  }
  function compatible(st,row){
    if(st.short.length+row.short.filter(d=>st.signed[d]!==0).length>112)return false;
    let intersect=0n;
    for(const [d,t] of row.cells){
      if(st.signed[d]>=0&&st.signed[d]!==t)return false;
      if(t?st.signed[rep[t]]===0:st.holes[d]||st.blocked[d])return false;
      const own=st.owners.get(d);
      if(own){if(t||(intersect&own))return false;intersect|=own;}
    }
    for(const d of row.blocked)if(st.signed[d]===0)return false;
    return true;
  }
  function extend(st,r){
    const x={signed:st.signed.slice(),holes:st.holes.slice(),short:st.short.slice(),blocked:st.blocked.slice(),owners:new Map(st.owners),hostCount:st.hostCount+1};
    const bit=1n<<BigInt(r.support);
    for(const [d,t] of r.cells){
      x.signed[d]=t;if(t)x.holes[rep[t]]=1;
      else if(st.signed[d]!==0){for(const b of x.short)markPair(x.blocked,d,b);x.short.push(d);}
      x.owners.set(d,(x.owners.get(d)||0n)|bit);
    }
    return x;
  }
  const banks=all.map((rows,i)=>{
    let clean=0;const accepted=[];
    for(const r of rows){
      if(r.cells.some(([d,t])=>{const k=d*N+t;return mask[k>>3]>>(k&7)&1;}))continue;
      clean++;
      const blocked=new Set();
      for(const a of r.short)for(const b of r.short)if(a<b)for(const d of sides(a,b))blocked.add(d);
      if(r.short.some(d=>blocked.has(d)))throw Error('native row is not a quadrangle');
      const row={...r,blocked:[...blocked]};
      if(compatible(initial,row)&&meets(row.space)){accepted.push(row);idx.set(i+','+r.id,row);}
    }
    cleanCounts.push(clean);initialCounts.push(accepted.length);return accepted;
  });
  const best=prior?.best?.slice()||[],pending=prior?prior.pending.slice():[[]];
  const witnesses=prior?.witnesses?.slice()||[],records=prior?.records?.slice()||[];
  function arcPick(st,chosen,limit) {
    const domains=banks.map((rows,s)=>chosen.has(s)?null:rows.filter(r=>compatible(st,r)));
    const touched=new Map(),trace=[];
    for(;;){
      let pivot=null;
      for(let s=0;s<domains.length;s++){
        const rows=domains[s];if(!rows)continue;
        if(!rows.length)return {pick:s,choices:[],trace};
        if(rows.length<=limit&&touched.get(s)!==rows.length&&(pivot===null||rows.length<domains[pivot].length))pivot=s;
      }
      if(pivot===null)break;
      const active=domains[pivot];touched.set(pivot,active.length);
      const extensions=active.map(r=>extend(st,r)),changes=[];
      for(let s=0;s<domains.length;s++)if(s!==pivot&&domains[s]){
        const rows=domains[s],next=rows.filter(r=>extensions.some(x=>compatible(x,r)));
        if(next.length!==rows.length){changes.push([s,rows.length,next.length]);domains[s]=next;}
        if(!next.length){trace.push([pivot,active.map(r=>r.id),changes]);return {pick:s,choices:[],trace};}
      }
      if(changes.length)trace.push([pivot,active.map(r=>r.id),changes]);
    }
    let pick=null;for(let s=0;s<domains.length;s++)if(domains[s]&&(pick===null||domains[s].length<domains[pick].length))pick=s;
    return {pick,choices:pick===null?null:domains[pick].map(r=>r.id),trace};
  }
  function visit(path){
    let st=initial;const chosen=new Set();
    for(const [s,i] of path){
      const r=idx.get(s+','+i);assert(r&&!chosen.has(s)&&compatible(st,r),'invalid continuation prefix');
      st=extend(st,r);chosen.add(s);
    }
    let pick=null,choices=null;
    let arc;
    if(input.arcLimit){arc=arcPick(st,chosen,input.arcLimit);pick=arc.pick;choices=arc.choices;}
    else for(let s=0;s<banks.length;s++)if(!chosen.has(s)){
      const list=[];
      for(const r of banks[s])if(compatible(st,r)){list.push(r.id);if(choices&&list.length>=choices.length)break;}
      if(!choices||list.length<choices.length){pick=s;choices=list;if(!list.length)break;}
    }
    if(path.length>best.length){best.splice(0,best.length,...path);}
    if(pick===null){witnesses.push(path);records.push([path,'COMPLETE_NATIVE_36']);return;}
    if(!choices.length){records.push(arc?[path,'ARC_EMPTY',pick,arc.trace]:[path,'EMPTY',pick]);return;}
    records.push(arc?[path,'ARC_BRANCH',pick,choices,arc.trace]:[path,'BRANCH',pick,choices]);
    for(let i=choices.length-1;i>=0;i--)pending.push([...path,[pick,choices[i]]]);
  }
  assert(Number.isInteger(budget)&&budget>0,'invalid node budget');
  for(let n=0;n<budget&&pending.length&&!witnesses.length;n++)visit(pending.pop());
  return {initial_native_domains:initialCounts,absolute_native_counts:cleanCounts,records,pending,best,witnesses,
    status:witnesses.length?'COMPLETE_NATIVE_FAMILY':pending.length?'PENDING':'EXCLUDED',ambient_solution:false};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [tree,census,index,limit,output,prev]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p));
  if(!output)throw Error('Expected PERIOD_WAVE PERIOD_CENSUS ZERO_BASED_CANDIDATE NODE_BUDGET OUTPUT [PRIOR]');
  const w=read(tree),second=read(census).survivors.find(x=>x.period===w.period).points,cand=w.candidates[Number(index)],c=prepare();
  if(!cand)throw Error('No such local table');
  const hash=raw=>createHash('sha256').update(raw).digest('hex');
  const mask=Buffer.from(c.absolute);for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
  if(hash(mask)!=='370956d79fcb8c30f7c86964c9bd7480db8d1466f1de5eea9223f119a24f04ea')throw Error('Wrong mask');
  const rows=nativeRows(Array.from({length:36},(_,i)=>i)),all=Array.from({length:36},(_,i)=>rows.get(i));
  const fingerprint=hash(JSON.stringify([w.period,second,cand.signs])),prior=prev?read(prev):null;
  if(prior&&prior.fingerprint!==fingerprint)throw Error('Wrong continuation');
  const arc=Number(process.env.NATIVE_ARC_LIMIT||0);
  if(!Number.isSafeInteger(arc)||arc<0||arc>64)throw Error('NATIVE_ARC_LIMIT must be between 0 and 64');
  const r=nativeFamilySearch({A:c.A,mask,all,first:c.fragments[0][1],second,signs:cand.signs,budget:Number(limit),arcLimit:arc},prior);
  writeFileSync(output,JSON.stringify({period:w.period,local_candidate:Number(index),fingerprint,arc_limit:arc,...r})+'\n');
  console.log(JSON.stringify({status:r.status,best:r.best.length,nodes:r.records.length,pending:r.pending.length}));
}
