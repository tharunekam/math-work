import {writeFileSync} from 'node:fs';
import {join} from 'node:path';
function extensionWitness(rows,u){
 const n=rows.length,all=(1<<n)-1;let hit=1<<u;
 for(const depth of [2,6,14]){if(depth>=n)continue;const memo=new Set;
  function paths(x,used,left){if(!left){hit|=1<<x;return}const key=used*32+x;if(memo.has(key))return;memo.add(key);
   for(let t=rows[x]&~used;t;t&=t-1){const b=t&-t;paths(31-Math.clz32(b),used|b,left-1)}}
  paths(u,1<<u,depth);if(hit===all)break
 }
 const missing=all&~hit;if(missing&(missing-1))return null;
 const path=[u],memo=new Set;
 function choose(x,used){if(path.length===n-1)return path.slice().reverse();const key=used*32+x;if(memo.has(key))return;
  for(let t=rows[x]&hit&~used;t;t&=t-1){const b=t&-t,v=31-Math.clz32(b);path.push(v);const h=choose(v,used|b);path.pop();if(h)return h}memo.add(key)}
 return choose(u,1<<u)||null
}
function minimalExtension(rows,u){
 if(!extensionWitness(rows,u))return null;const n=rows.length,take=rows.slice();
 for(let v=2;v<n;v++)for(let i=0;i<v-1;i++)if(take[i]&(1<<v)){
  take[i]^=1<<v;take[v]^=1<<i;if(!extensionWitness(take,u)){take[i]|=1<<v;take[v]|=1<<i}}
 const front=extensionWitness(take,u),chords=[];
 for(let v=2;v<n;v++)for(let i=0;i<v-1;i++)if(take[i]&(1<<v))chords.push([i,v]);
 if(!front||front.length!==n-1||front.at(-1)!==u||new Set(front).size!==front.length||front.some((v,i)=>i&&!(take[front[i-1]]&(1<<v))))throw Error("invalid extension witness");
 return {u,front,chords}
}
function exposedCnf(n,ambient){
 if(!Number.isInteger(n)||n<3||n>21)throw Error("graph order");
 const clauses=[],edge=Array.from({length:n},()=>Array(n).fill(0));
 let count=0;for(let v=1;v<n;v++)for(let u=0;u<v;u++)edge[u][v]=edge[v][u]=++count;
 const d2=Array.from({length:n},()=>++count),high=Array.from({length:n},()=>++count);
 const exposed=Array.from({length:n},()=>++count);
 const fixedForbidden=(u,v)=>[3,7,15].includes(Math.abs(v-u));
 function choose(xs,k,start,p,op){if(!k){op(p);return}
  for(let j=start;j<=xs.length-k;j++)choose(xs,k-1,j+1,[...p,xs[j]],op)}
 function atLeast(arr,k,guard=[]){if(k<=0)return;
  if(arr.length<k){clauses.push(guard.slice());return}
  choose(arr,k-1,0,[],omit=>clauses.push([...guard,...arr.filter(v=>!omit.includes(v))]))}
 function atMost(arr,k,guard=[]){if(k<0){clauses.push(guard.slice());return}
  choose(arr,k+1,0,[],s=>clauses.push([...guard,...s.map(e=>-e)]))}
 for(let i=1;i<n;i++)clauses.push([edge[i-1][i]]);
 for(let v=2;v<n;v++)for(let u=0;u<v-1;u++)if(fixedForbidden(u,v))clauses.push([-edge[u][v]]);
 for(let i=0;i<n;i++){
  const fixed=(i>0?1:0)+(i+1<n?1:0),xs=edge[i].filter((e,j)=>e&&Math.abs(j-i)>1&&!fixedForbidden(i,j));
  atLeast(xs,2-fixed,[-exposed[i]]);atLeast(xs,3-fixed,[d2[i],-exposed[i]]);atMost(xs,2-fixed,[-d2[i]]);
  atLeast(xs,2-fixed-(ambient-n));atLeast(xs,3-fixed-(ambient-n),[d2[i]]);
  atMost(xs,3-fixed,[high[i]]);atLeast(xs,4-fixed,[-high[i],-exposed[i]]);atLeast(xs,4-fixed-(ambient-n),[-high[i]]);
 }
 atMost(d2,2);
 for(let v=1;v<n;v++)for(let u=0;u<v;u++){if(fixedForbidden(u,v))continue;
  const g=Math.abs(v-u)===1?[]:[-edge[u][v]];clauses.push([...g,-d2[u],-d2[v]],[...g,-high[u],-high[v]],[...g,-d2[u],-high[v]],[...g,-d2[v],-high[u]])}
 const before=clauses.length;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
  for(const p of [[a,b,c,d],[a,b,d,c],[a,c,b,d]]){let fixed=false;const lits=[];for(let j=0;j<4;j++){
   const u=p[j],v=p[(j+1)%4];if(fixedForbidden(u,v))fixed=true;else if(Math.abs(v-u)>1)lits.push(-edge[u][v])}if(!fixed)clauses.push(lits)}
 }
 return {order:n,variables:count,edges:edge,d2,high,exposed,clauses,structural_clauses:before}
}


function incrementalExposures(n,ambient,opts={}){
 if(ambient<n)throw Error("ambient smaller than path");
 const board=exposedCnf(n,ambient),db=board.clauses,seed=pathChordCuts(n,opts.width??2);
 const candidates=Array.from({length:n-2},(_,i)=>i+2).filter(i=>![3,7,15].includes(i));
 const assumptions=[];
 if(opts.firstChord!==undefined){
  const index=opts.firstChord===0?candidates.length:candidates.indexOf(opts.firstChord);if(index<0)throw Error("impossible chord");
  for(const v of candidates.slice(0,index))assumptions.push(-board.edges[0][v]);if(opts.firstChord!==0)assumptions.push(board.edges[0][opts.firstChord]);
  for(const a of assumptions)db.push([a])
 }
 const keys=new Set(db.map(c=>c.slice().sort((a,b)=>a-b).join(',')));
 const witnesses=[],start=Array.from({length:n},(_,i)=>i);
 let cycles=0,exposure=0,models=0,conflicts=0;
 function lemma(p,cycle){
  if(new Set(p).size!==p.length||p.some(v=>!Number.isInteger(v)||v<0||v>=n))throw Error("illegal path");
  if(cycle?![4,8,16].includes(p.length):p.length!==n)throw Error("wrong witness size");
  const clause=[];for(let i=0;i<p.length-(cycle?0:1);i++){const a=p[i],b=p[(i+1)%p.length];if(Math.abs(a-b)!==1)clause.push(-board.edges[a][b])}
  for(const edge of clause){if(!Number.isInteger(edge)||edge>=0)throw Error("edge index")}
  if(!cycle)clause.push(board.exposed[p[0]]);
  clause.sort((a,b)=>a-b);const key=clause.join(',');if(keys.has(key))return false;
  keys.add(key);db.push(clause);witnesses.push({cycle,path:p});if(cycle)cycles++;else exposure++;return true
 }
 for(const p of seed.cycles)lemma(p,true);
 const rotations=new Set;let front=[start];rotations.add(start.join(','));
 for(let level=0;front.length&&level<=(opts.rotate??2);level++){
  const next=[];for(const p of front){for(const path of [p,p.slice().reverse()]){
   lemma(path,false);
   if(level===(opts.rotate??2))continue;
   for(let i=1;i<n-1;i++){
    if([3,7,15].includes(Math.abs(path[0]-path[i+1])))continue;
    const v=path.slice(0,i+1).reverse().concat(path.slice(i+1)),a=v.join(','),b=v.slice().reverse().join(','),k=a<b?a:b;
    if(!rotations.has(k)){rotations.add(k);next.push(v)}
   }
  }}front=next
 }
 function getPath(rows,first){const stack=[first],dead=new Set,all=(1<<n)-1;
  function search(u,m){if(m===all)return stack.slice();const k=m*32+u;if(dead.has(k))return;
   for(let t=rows[u]&~m;t;t&=t-1){const bit=t&-t,v=31-Math.clz32(bit);stack.push(v);const hit=search(v,m|bit);stack.pop();if(hit)return hit}
   dead.add(k)
  }
  return search(first,1<<first)
 }
 const seedCount=db.length;let surviving;const freshCuts=[];
 function onModel(truth){
  if(models>(opts.models??5000))throw Error('model limit '+models);
  const initial=db.length;models++;const rows=board.edges.map(r=>r.reduce((s,e,i)=>e&&truth[e]===1?s|(1<<i):s,0));let added=0;
  for(const p of powerCycles(rows,32)){for(const a of [p,p.map(i=>n-1-i)])added+=+lemma(a,true)}
  for(let u=0;u<n;u++)if(truth[board.exposed[u]]!==1){const p=getPath(rows,u);if(p){for(const a of [p,p.map(i=>n-1-i),p.slice().reverse(),p.slice().reverse().map(i=>n-1-i)])added+=+lemma(a,false)}}
  if(!added){for(let u=0;u<n;u++)if(truth[board.exposed[u]]!==1){
   const w=minimalExtension(rows,u);if(!w)continue;
   for(const record of [w,{u:n-1-u,front:w.front.map(i=>n-1-i),chords:w.chords.map(([a,b])=>[n-1-b,n-1-a])}]){
    const clause=[board.exposed[record.u],...record.chords.map(([a,b])=>-board.edges[a][b])].sort((a,b)=>a-b);
    const key=clause.join(',');if(!keys.has(key)){keys.add(key);db.push(clause);freshCuts.push(record);added++}
   }
  }}
  if(!added){const yes=list=>list.flatMap((v,i)=>truth[v]===1?[i]:[]);
    const actual=rows.flatMap((_,i)=>getPath(rows,i)?[i]:[]);
    const names=yes(board.exposed);if(actual.some(u=>!names.includes(u))||powerCycles(rows,1).length)throw Error("invalid stable model");
    surviving={result:"locally feasible",n,ambient,seedCount,models,conflicts,rows,canonical_exposed:actual,d2:yes(board.d2),high:yes(board.high),cycles,exposure};
   }
   return db.slice(initial)
 }
 const d=incrementalCdcl(db,board.variables,{onModel,limit:opts.limit??200000,proof:opts.proof===true});
 if(d.sat){if(!surviving)throw Error("missing stable model");return surviving}
 const report={result:"UNSAT",n,ambient,variables:board.variables,seedCount,firstChord:opts.firstChord,assumptions,models,cycles,exposure,final:db.length,conflicts:d.conflicts,decisions:d.decisions,searchVisits:d.visits,freshCuts:freshCuts.length};
 if(!opts.proof)return report;
 const pkt=watchedRup(db,d.proof,board.variables);replayRup(pkt,board.variables);report.core=[pkt.base,pkt.used,pkt.hints];report.watchVisits=pkt.watch_visits;
 return {report,packet:pkt,witnesses,freshCuts}
}
function pathChordCuts(n,limits=3){
 const chords=[],cuts=[],bits=(m)=>{let count=0;for(;m;m&=m-1)count++;return count};
 for(let v=2;v<n;v++)for(let u=0;u<v-1;u++)chords.push({u,v,mask:((1<<(v-u))-1)<<u});
 let queried=0,valid=0;const singles=new Set,pairs=new Set,bySize={};
 function cycleFor(ids,mask){queried++;const len=bits(mask)+ids.length;if(![4,8,16].includes(len))return;
  const rows=Array(n).fill(0);
  for(let b=mask;b;b&=b-1){const u=31-Math.clz32(b&-b);rows[u]|=1<<(u+1);rows[u+1]|=1<<u}
  for(const i of ids){const {u,v}=chords[i];rows[u]|=1<<v;rows[v]|=1<<u}
  if(rows.some(r=>r&&bits(r)!==2))return;
  const first=rows.findIndex(r=>r);const path=[];let prev=-1,cur=first;
  do{path.push(cur);const options=rows[cur] & ~(prev<0?0:1<<prev),v=31-Math.clz32(options&-options);prev=cur;cur=v}while(cur!==first&&path.length<=n);
  if(path.length!==len||cur!==first)return;
  if(new Set(path).size!==path.length||path.some((u,i)=>!(rows[u]&(1<<path[(i+1)%len]))))throw Error("invalid constructed cycle");
  const physical=[];for(let i=0;i<len;i++){const u=path[i],v=path[(i+1)%len];if(Math.abs(u-v)>1)physical.push(n*Math.max(u,v)+Math.min(u,v))}
  const declared=ids.map(i=>n*chords[i].v+chords[i].u);
  if(physical.sort((a,b)=>a-b).join()!==declared.sort((a,b)=>a-b).join())throw Error("lost chord");
  const key=ids.join(',');if(ids.length===1)singles.add(ids[0]);if(ids.length===2)pairs.add(key);bySize[ids.length]=(bySize[ids.length]??0)+1;valid++;cuts.push(path)
 }
 for(let k=1;k<=limits;k++){
  function search(ids,start,mask){if(ids.length===k){cycleFor(ids,mask);return}
   for(let i=start;i<=chords.length-(k-ids.length);i++){
    if(singles.has(i)||ids.some(j=>pairs.has(j+','+i)))continue;
    search([...ids,i],i+1,mask^chords[i].mask)
   }
  }
  search([],0,0)
 }
 return {n,queried,valid,bySize,cycles:cuts}
}

function powerCycles(rows,limit=128){
 const n=rows.length,out=[];
 for(const k of [4,8,16]){if(k>n)continue;
  for(let first=0;first<=n-k;first++){
   function dfs(path,seen){const u=path.at(-1);
    if(path.length===k){if((rows[u]&(1<<first))&&path[1]<u){out.push(path.slice());if(out.length>=limit)return true}return false}
    let avail=rows[u]&~seen&~((1<<(first+1))-1);
    for(;avail;avail&=avail-1){const v=31-Math.clz32(avail&-avail);path.push(v);if(dfs(path,seen|(1<<v)))return true;path.pop()}return false
   }
   if(dfs([first],1<<first))return out
  }
 }
 return out
}

function cdcl(clauses,n,options={}){
 const offset=n,at=lit=>lit+offset;
 const values=new Int8Array(n+1),levels=new Int32Array(n+1),reason=new Int32Array(n+1),phase=new Int8Array(n+1).fill(-1),score=new Float64Array(n+1),seen=new Uint8Array(n+1);
 const trail=[],cut=[],db=[],watches=Array.from({length:2*n+1},()=>[]),proof=[];
 let head=0,gain=1,conflicts=0,decisions=0,restarts=0,restartAt=128,currentLimit=128,work=0;
 function val(l){return l>0?values[l]:-values[-l]}
 function enqueue(l,why){const v=Math.abs(l);if(values[v])return val(l)>0;values[v]=l>0?1:-1;phase[v]=values[v];levels[v]=cut.length;reason[v]=why;trail.push(l);return true}
 function save(c){const id=db.length;db.push(c);if(c.length>=2){watches[at(c[0])].push(id);watches[at(c[1])].push(id)}return id}
 function learnt(c){if(options.proof)proof.push(c.slice());return save(c)}
 function finish(sat){return {sat,assignment:values,conflicts,decisions,restarts,visits:work,proof}}
 for(const c0 of clauses){const c=c0.slice(),id=save(c);for(const l of c)score[Math.abs(l)]+=1/Math.max(1,c.length);
  if(!c.length||(c.length===1&&!enqueue(c[0],id))){if(options.proof)proof.push([]);return finish(false)}}
 function propagate(){
  while(head<trail.length){const falseLit=-trail[head++],ws=watches[at(falseLit)];let j=0;
   while(j<ws.length){const id=ws[j],c=db[id];work++;
    if(c[0]===falseLit){c[0]=c[1];c[1]=falseLit}
    if(c[1]!==falseLit)throw Error("watch corruption");
    if(val(c[0])>0){j++;continue}
    let k=2;while(k<c.length&&val(c[k])<0)k++;
    if(k<c.length){const a=c[k];c[k]=falseLit;c[1]=a;watches[at(a)].push(id);ws[j]=ws[ws.length-1];ws.pop();continue}
    if(!enqueue(c[0],id))return id;j++
   }
  }return -1
 }
 function back(level){if(cut.length<=level)return;const saved=cut[level];for(let i=trail.length-1;i>=saved;i--)values[Math.abs(trail[i])]=0;trail.length=saved;head=Math.min(head,saved);cut.length=level}
 function analyze(confl){const out=[0],marked=[];let open=0,i=trail.length-1,p=0,id=confl;
  do{if(id<0)throw Error("decision encountered before UIP");
   for(const l of db[id]){const v=Math.abs(l);if(v===Math.abs(p)||seen[v]||!levels[v])continue;seen[v]=1;marked.push(v);score[v]+=gain;
    if(levels[v]===cut.length)open++;else out.push(l)}
   while(i>=0&&!seen[Math.abs(trail[i])])i--;if(i<0||open===0)throw Error("empty UIP frontier");p=trail[i--];const v=Math.abs(p);seen[v]=0;open--;id=reason[v]
  }while(open);
  out[0]=-p;let b=0,k=1;for(let j=1;j<out.length;j++){const lv=levels[Math.abs(out[j])];if(lv>b){b=lv;k=j}}
  if(out.length>1)[out[1],out[k]]=[out[k],out[1]];for(const v of marked)seen[v]=0;return {out,b}
 }
 for(;;){
  const conflict=propagate();
  if(conflict>=0){conflicts++;if(conflicts>(options.limit??100000))throw Error("conflict budget "+conflicts);
   if(!cut.length){if(options.proof)proof.push([]);return finish(false)}
   const {out,b}=analyze(conflict);back(b);const id=learnt(out);if(!enqueue(out[0],id))throw Error("nonasserting clause");
   gain/=0.96;if(gain>1e60){for(let i=1;i<=n;i++)score[i]*=1e-55;gain*=1e-55}
   continue
  }
  if(conflicts>=restartAt&&cut.length){back(0);restarts++;currentLimit=Math.floor(currentLimit*1.3);restartAt=conflicts+currentLimit;continue}
  let next=0,best=-1;for(let i=1;i<=n;i++)if(!values[i]&&score[i]>best){best=score[i];next=i}
  if(!next){if(!db.every(c=>c.some(l=>val(l)>0)))throw Error("wrong satisfying assignment");return finish(true)}
  decisions++;cut.push(trail.length);enqueue(phase[next]*next,-1)
 }
}

function tinySat(clauses,variables,limit=1e5){
 let calls=0;const assignment=new Int8Array(variables+1),trail=[];
 function set(lit){const v=Math.abs(lit),bit=Math.sign(lit);if(assignment[v]===-bit)return false;if(!assignment[v]){assignment[v]=bit;trail.push(v)}return true}
 function visit(){if(++calls>limit)throw Error("small SAT replay state limit");let next;
  for(;;){let changed=false;next=null;for(const c of clauses){let unit=0,len=0,ok=false;for(const l of c){const z=assignment[Math.abs(l)]*Math.sign(l);if(z===1){ok=true;break}if(z===0){unit=l;len++}}if(ok)continue;
   if(!len)return false;if(len===1){if(!set(unit))return false;changed=true}else if(!next||len<next[0])next=[len,unit]}
   if(!changed)break
  }
  if(!next)return true;for(const sign of [1,-1]){const ptr=trail.length;if(set(sign*next[1])&&visit())return true;while(trail.length>ptr)assignment[trail.pop()]=0}return false
 }
 const sat=visit();return {sat,calls,assignment}
}

function smallPathSat(n,cnf,seed,find,solver,limit=1e5){
 const q=cnf(n),chords=seed(n),seen=new Set(q.clauses.map(c=>c.slice().sort((a,b)=>a-b).join(',')));
 let initial=q.clauses.length,seeded=0,calls=0,rounds=0,added=0;const witnesses=[];
 function add(path){if(![4,8,16].includes(path.length)||new Set(path).size!==path.length||path.some(v=>v<0||v>=n))throw Error("bad clause witness");const c=[];
  for(let i=0;i<path.length;i++){const u=path[i],v=path[(i+1)%path.length];if(Math.abs(u-v)>1)c.push(-q.edges[u][v])}
  c.sort((a,b)=>a-b);if(seen.has(c.join()))return false;seen.add(c.join());q.clauses.push(c);return true
 }
 for(const p of chords.cycles)seeded+=Number(add(p));
 for(;;){const d=solver(q.clauses,q.variables,limit);calls+=d.calls;if(!d.sat)break;rounds++;
  const rows=q.edges.map(es=>es.reduce((v,e,u)=>e&&d.assignment[e]===1?v|(1<<u):v,0)),found=find(rows);
  if(!found.length)throw Error("surviving cycle-free model: "+JSON.stringify(rows));
  let progress=0;for(const p of found){if(add(p)){progress++;witnesses.push(p)}const rev=p.map(i=>n-1-i);if(add(rev)){progress++;witnesses.push(rev)}}
  if(!progress)throw Error("blocking failed");added+=progress
 }
 return {order:n,variables:q.variables,initial,seeded,rounds,added,search_states:calls,final:q.clauses.length,witnesses}
}

function closeWithCycles(n,cnf,seed,find,solver,opts={}){
 const q=cnf(n),chords=seed(n,opts.width??3),seen=new Set(q.clauses.map(c=>c.slice().sort((a,b)=>a-b).join(',')));
 let initial=q.clauses.length,seeded=0,calls=0,rounds=0,added=0,decisions=0;const witnesses=[];
 function add(path){if(![4,8,16].includes(path.length)||new Set(path).size!==path.length||path.some(v=>v<0||v>=n))throw Error("bad clause witness");const c=[];
  for(let i=0;i<path.length;i++){const u=path[i],v=path[(i+1)%path.length];if(Math.abs(u-v)>1)c.push(-q.edges[u][v])}
  c.sort((a,b)=>a-b);if(seen.has(c.join()))return false;seen.add(c.join());q.clauses.push(c);return true
 }
 for(const p of chords.cycles)seeded+=Number(add(p));
 for(;;){const d=solver(q.clauses,q.variables,{limit:opts.limit??80000});calls+=d.conflicts;decisions+=d.decisions;if(!d.sat)break;rounds++;
  const rows=q.edges.map(es=>es.reduce((v,e,u)=>e&&d.assignment[e]===1?v|(1<<u):v,0)),found=find(rows,opts.cycles??64);
  for(let i=0;i<n;i++){const deg=rows[i].toString(2).replaceAll('0','').length;const truth=l=>d.assignment[Math.abs(l)]*Math.sign(l)>0;if(deg<2||truth(q.d2[i])!==(deg===2)||truth(q.high[i])!==(deg>=4))throw Error('wrong actual vertex degree')}
  if(!found.length)throw Error("surviving cycle-free model: "+JSON.stringify(rows));
  let progress=0;for(const p of found){if(add(p)){progress++;witnesses.push(p)}const rev=p.map(i=>n-1-i);if(add(rev)){progress++;witnesses.push(rev)}}
  if(!progress)throw Error("blocking failed");added+=progress
 }
 const d=solver(q.clauses,q.variables,{limit:opts.limit??80000,proof:true});if(d.sat)throw Error('final proof absent');return {result:{order:n,variables:q.variables,initial,seeded,rounds,added,conflicts:calls,decisions,final:q.clauses.length,final_conflicts:d.conflicts,learned_clauses:d.proof.length,witnesses},cnf:q,proof:d.proof}
}

function certifyRup(original,derivation,n){
 if(!derivation.length||derivation.at(-1).length)throw Error("missing empty clause");
 const db=original.map(c=>c.slice()),parents=[];
 for(const clause of derivation){
  const assign=new Int8Array(n+1),because=new Int32Array(n+1).fill(-1),order=new Int32Array(n+1);let time=0;
  function value(l){return assign[Math.abs(l)]*Math.sign(l)}
  function set(l,why){const v=Math.abs(l);if(assign[v])throw Error("reassigned proof variable");assign[v]=Math.sign(l);because[v]=why;order[v]=++time}
  for(const l of clause){if(!Number.isInteger(l)||!l||Math.abs(l)>n)throw Error("literal range");if(!value(l))set(-l,-1);else if(value(l)>0)throw Error("tautological learn")}
  let conflict=-1;
  while(conflict<0){const initial=time;
   for(let j=0;j<db.length;j++){let none=true,one=0,many=false;
    for(const l of db[j]){const v=value(l);if(v>0){none=false;break}if(v===0){if(one){many=true;break}one=l}}
    if(!none||many)continue;if(!one){conflict=j;break}set(one,j)
   }
   if(initial===time&&conflict<0)throw Error("non-RUP learned clause "+db.length)
  }
  const used=new Set();const hints=[];
  function trace(id,implied){if(used.has(id))return;used.add(id);
   for(const l of db[id]){const v=Math.abs(l);if(v===implied)continue;
    if(value(l)!==-1)throw Error("invalid conflict explanation");if(because[v]>=0)trace(because[v],v)
   }
   hints.push(id)
  }
  trace(conflict,0);parents.push(hints);db.push(clause)
 }
 const core=new Set,sequence=[];
 function need(id){if(core.has(id))return;core.add(id);if(id>=original.length){for(const d of parents[id-original.length]){if(d>=id)throw Error("forward LRAT hint");need(d)}sequence.push(id)}}
 need(db.length-1);const axioms=[...core].filter(i=>i<original.length).sort((a,b)=>a-b),live=sequence.sort((a,b)=>a-b),renum=new Map(axioms.map((v,i)=>[v,i]));live.forEach((v,i)=>renum.set(v,i+axioms.length));
 const rows=live.map(i=>({clause:db[i],hints:parents[i-original.length].map(j=>renum.get(j))}));
 return {axioms,rows,physical:axioms.map(i=>db[i]),original:original.length,learned:derivation.length,used:live.length,base:axioms.length,hints:rows.reduce((a,r)=>a+r.hints.length,0)}
}

function replayRup(packet,n){
 const db=packet.physical.map(c=>c.slice());for(const r of packet.rows){const trail=new Int8Array(n+1);for(const l of r.clause){const v=Math.abs(l);if(trail[v])throw Error("duplicate assumption");trail[v]=-Math.sign(l)}
  let dead=false;for(const j of r.hints){if(dead||!Number.isInteger(j)||j<0||j>=db.length)throw Error("malformed dependency");let unit=null,count=0;
   for(const x of db[j]){const y=trail[Math.abs(x)]*Math.sign(x);if(y>0)throw Error("satisfied hinted clause");if(y===0){unit=x;count++}}
   if(!count){dead=true;continue}if(count!==1)throw Error("nonunit hint");trail[Math.abs(unit)]=Math.sign(unit)}
  if(!dead)throw Error("missing local contradiction");db.push(r.clause)
 }if(!db.length||db.at(-1).length)throw Error("missing terminal contradiction");return true
}
function incrementalCdcl(clauses,n,options={}){
 const offset=n,at=lit=>lit+offset;
 const values=new Int8Array(n+1),levels=new Int32Array(n+1),reason=new Int32Array(n+1),phase=new Int8Array(n+1).fill(-1),score=new Float64Array(n+1),seen=new Uint8Array(n+1);
 const trail=[],cut=[],db=[],watches=Array.from({length:2*n+1},()=>[]),proof=[];
 let head=0,gain=1,conflicts=0,decisions=0,restarts=0,restartAt=128,currentLimit=128,work=0;
 function val(l){return l>0?values[l]:-values[-l]}
 function enqueue(l,why){const v=Math.abs(l);if(values[v])return val(l)>0;values[v]=l>0?1:-1;phase[v]=values[v];levels[v]=cut.length;reason[v]=why;trail.push(l);return true}
 function save(c){const id=db.length;db.push(c);if(c.length>=2){watches[at(c[0])].push(id);watches[at(c[1])].push(id)}return id}
 function learnt(c){if(options.proof)proof.push(c.slice());return save(c)}
 function finish(sat){return {sat,assignment:values,conflicts,decisions,restarts,visits:work,proof}}
 for(const c0 of clauses){const c=c0.slice(),id=save(c);for(const l of c)score[Math.abs(l)]+=1/Math.max(1,c.length);
  if(!c.length||(c.length===1&&!enqueue(c[0],id))){if(options.proof)proof.push([]);return finish(false)}}
 function propagate(){
  while(head<trail.length){const falseLit=-trail[head++],ws=watches[at(falseLit)];let j=0;
   while(j<ws.length){const id=ws[j],c=db[id];work++;
    if(c[0]===falseLit){c[0]=c[1];c[1]=falseLit}
    if(c[1]!==falseLit)throw Error("watch corruption");
    if(val(c[0])>0){j++;continue}
    let k=2;while(k<c.length&&val(c[k])<0)k++;
    if(k<c.length){const a=c[k];c[k]=falseLit;c[1]=a;watches[at(a)].push(id);ws[j]=ws[ws.length-1];ws.pop();continue}
    if(!enqueue(c[0],id))return id;j++
   }
  }return -1
 }
 function back(level){if(cut.length<=level)return;const saved=cut[level];for(let i=trail.length-1;i>=saved;i--)values[Math.abs(trail[i])]=0;trail.length=saved;head=Math.min(head,saved);cut.length=level}
 function analyze(confl){const out=[0],marked=[];let open=0,i=trail.length-1,p=0,id=confl;
  do{if(id<0)throw Error("decision encountered before UIP");
   for(const l of db[id]){const v=Math.abs(l);if(v===Math.abs(p)||seen[v]||!levels[v])continue;seen[v]=1;marked.push(v);score[v]+=gain;
    if(levels[v]===cut.length)open++;else out.push(l)}
   while(i>=0&&!seen[Math.abs(trail[i])])i--;if(i<0||open===0)throw Error("empty UIP frontier");p=trail[i--];const v=Math.abs(p);seen[v]=0;open--;id=reason[v]
  }while(open);
  out[0]=-p;let b=0,k=1;for(let j=1;j<out.length;j++){const lv=levels[Math.abs(out[j])];if(lv>b){b=lv;k=j}}
  if(out.length>1)[out[1],out[k]]=[out[k],out[1]];for(const v of marked)seen[v]=0;return {out,b}
 }
 for(;;){
  const conflict=propagate();
  if(conflict>=0){conflicts++;if(conflicts>(options.limit??100000))throw Error("conflict budget "+conflicts);
   if(!cut.length){if(options.proof)proof.push([]);return finish(false)}
   const {out,b}=analyze(conflict);back(b);const id=learnt(out);if(!enqueue(out[0],id))throw Error("nonasserting clause");
   gain/=0.96;if(gain>1e60){for(let i=1;i<=n;i++)score[i]*=1e-55;gain*=1e-55}
   continue
  }
  if(conflicts>=restartAt&&cut.length){back(0);restarts++;currentLimit=Math.floor(currentLimit*1.3);restartAt=conflicts+currentLimit;continue}
  let next=0,best=-1;for(let i=1;i<=n;i++)if(!values[i]&&score[i]>best){best=score[i];next=i}
  if(!next){
   if(!db.every(c=>c.some(l=>val(l)>0)))throw Error("wrong satisfying assignment");
   const newClauses=options.onModel(values);
   if(!newClauses.length)return finish(true);
   back(0);
   // Put nonfalse literals first because earlier assignments have already been propagated.
   for(const original of newClauses){
    const c=original.slice().sort((a,b)=>val(b)-val(a)),id=save(c);
    for(const l of c)score[Math.abs(l)]+=1/Math.max(1,c.length);
    if(!c.length||val(c[0])<0||(val(c[0])===0&&(c.length===1||val(c[1])<0)&&!enqueue(c[0],id))){
      if(options.proof)proof.push([]);return finish(false)
    }
   }
   continue
  }
  decisions++;cut.push(trail.length);enqueue(phase[next]*next,-1)
 }
}

function watchedRup(original,derivation,n){
 if(!derivation.length||derivation.at(-1).length)throw Error("missing empty clause");
 const db=[],watch=Array.from({length:2*n+1},()=>[]),roots=[],empty=[],parents=[];
 const state=new Int8Array(n+1),reason=new Int32Array(n+1),stamp=new Uint32Array(n+1);
 let epoch=0,visits=0;
 function register(lits){
  const c=lits.slice(),id=db.length;db.push(c);
  if(c.length>=2){watch[n+c[0]].push(id);watch[n+c[1]].push(id)}else if(c.length===1)roots.push(id);else empty.push(id)
 }
 for(const c of original)register(c);
 const value=l=>stamp[Math.abs(l)]===epoch?state[Math.abs(l)]*Math.sign(l):0;
 for(const clause of derivation){
  epoch++;const queue=[];let head=0,conflict=empty.length?empty[0]:-1;
  const set=(l,why)=>{const v=Math.abs(l);if(stamp[v]===epoch)return value(l)>0;stamp[v]=epoch;state[v]=Math.sign(l);reason[v]=why;queue.push(l);return true};
  for(const l of clause){if(!Number.isInteger(l)||!l||Math.abs(l)>n||!set(-l,-1))throw Error("invalid assumption")}
  for(const id of roots){if(conflict>=0)break;if(!set(db[id][0],id))conflict=id}
  while(conflict<0&&head<queue.length){
   const bad=-queue[head++],list=watch[n+bad];let j=0;
   while(j<list.length){
    const id=list[j],c=db[id];visits++;
    if(c[0]===bad)[c[0],c[1]]=[c[1],c[0]];
    if(c[1]!==bad)throw Error("unexpected watch");
    if(value(c[0])>0){j++;continue}
    let k=2;while(k<c.length&&value(c[k])<0)k++;
    if(k<c.length){const replacement=c[k];c[k]=bad;c[1]=replacement;watch[n+replacement].push(id);list[j]=list.at(-1);list.pop();continue}
    if(!set(c[0],id)){conflict=id;break}j++
   }
  }
  if(conflict<0)throw Error("reverse unit propagation did not close line "+db.length);
  const refs=[],needed=new Set;
  function trace(id,unit){if(needed.has(id))return;needed.add(id);for(const l of db[id]){
   const v=Math.abs(l);if(v===unit)continue;if(value(l)!==-1)throw Error("unsupported dependency");
   if(reason[v]>=0)trace(reason[v],v)
  }refs.push(id)}
  trace(conflict,0);parents.push(refs);register(clause)
 }
 const hit=new Uint8Array(db.length),stack=[db.length-1];while(stack.length){
  const i=stack.pop();if(hit[i])continue;hit[i]=1;if(i<original.length)continue;
  for(const j of parents[i-original.length]){if(j>=i)throw Error("forward reference");stack.push(j)}
 }
 const remap=new Int32Array(db.length),axioms=[],live=[];
 for(let i=0;i<db.length;i++)if(hit[i]){remap[i]=axioms.length+live.length;(i<original.length?axioms:live).push(i)}
 const rows=live.map(i=>({clause:derivation[i-original.length].slice(),hints:parents[i-original.length].map(j=>remap[j])}));
 return {axioms,rows,physical:axioms.map(i=>original[i]),original:original.length,learned:derivation.length,used:rows.length,
   base:axioms.length,hints:rows.reduce((a,r)=>a+r.hints.length,0),watch_visits:visits}
}function graphReasons(cnf,required,find){
 const n=cnf.order,features=[["unused",-1,-1]],hist={},evidence=[];
 for(let v=1;v<n;v++)for(let u=0;u<v;u++)features[cnf.edges[u][v]]=["edge",u,v];
 for(let i=0;i<n;i++){features[cnf.d2[i]]=["two",i];features[cnf.high[i]]=["large",i];features[cnf.exposed[i]]=["covered",i]}
 const bits=m=>{let s=0;for(;m;m&=m-1)s++;return s},which=m=>31-Math.clz32(m&-m);
 const spine=Array.from({length:n},(_,i)=>(i?1<<(i-1):0)|(i+1<n?1<<(i+1):0));
 const fixed=Array.from({length:n},(_,i)=>{let a=1<<i;for(let v=0;v<n;v++)if([3,7,15].includes(Math.abs(i-v)))a|=1<<v;return a});
 function reason(c){
  const E=spine.slice(),missing=Array(n).fill(0);let two=0,ordinary=0,large=0,small=0,covered=0,uncovered=0;
  for(const lit of c){const f=features[Math.abs(lit)];if(!f)throw Error("untranslated aux variable");const [kind,u,v]=f,truth=lit<0;
   if(kind==='edge'){const rows=truth?E:missing;rows[u]|=1<<v;rows[v]|=1<<u}
   else if(kind==='two'){if(truth)two|=1<<u;else ordinary|=1<<u}
   else if(kind==='large'){if(truth)large|=1<<u;else small|=1<<u}else if(kind==='covered'){if(truth)covered|=1<<u;else uncovered|=1<<u}else throw Error("invalid vertex variable")
  }
  for(let u=0;u<n;u++){if(E[u]&missing[u])return ["absent",u,which(E[u]&missing[u])]}
  if(bits(two)>2)return ["three"];
  for(let u=0;u<n;u++){if(two&(1<<u)){if(E[u]&two)return ["adjacent",u,which(E[u]&two)];if(E[u]&large)return ["near",u,which(E[u]&large)]}
   if((large&(1<<u))&&(E[u]&large))return ["independent",u,which(E[u]&large)]}
  for(let u=0;u<n;u++){
   const floor=(large&(1<<u))?4:(ordinary&(1<<u))?3:2;
   const cap=(two&(1<<u))?2:(small&(1<<u))?3:n;
   if(bits(E[u])>cap)return ["over",u];if((covered&(1<<u))&&n-bits(missing[u]|fixed[u])<floor)return ["short",u]
  }
  const cycle=find(E,1)[0];
  if(cycle){for(let i=0;i<cycle.length;i++){const u=cycle[i],v=cycle[(i+1)%cycle.length];if(!(E[u]&(1<<v)))throw Error("missing physical edge")}
   return ["cycle",cycle]
  }
  for(let u=0;u<n;u++)if(uncovered&(1<<u)){
   const path=[u],visited=new Set;
   function walk(x,used){if(path.length===n)return path.slice();const key=used*32+x;if(visited.has(key))return;
    for(let t=E[x]&~used;t;t&=t-1){const b=t&-t,j=31-Math.clz32(b);path.push(j);const hit=walk(j,used|b);path.pop();if(hit)return hit}visited.add(key)}
   const p=walk(u,1<<u);if(p)return ["expose",u,p.slice(1).reverse()]
  }
  for(let u=0;u<n;u++)if(uncovered&(1<<u)){const front=extensionWitness(E,u);if(front)return ["outside",u,front]}
  throw Error("no graph reason for "+JSON.stringify(c))
 }
 for(const i of required){const r=reason(cnf.clauses[i]);evidence.push(r);hist[r[0]]=(hist[r[0]]??0)+1}
 return {features,required,evidence,hist}
}
function verifyReasons(model,clauses,packet,checkEvents){
 const n=model.order,decode=packet.features,poly=[3,7,15],frequency={};
 function occurs(C,positive,kind,u,v=-1){return C.some(l=>{if((l>0)!==positive)return false;
  const [t,a,b]=decode[Math.abs(l)];return t===kind&&(t==="edge"?((a===u&&b===v)||(a===v&&b===u)):a===u)})}
 const base=Array.from({length:n},(_,u)=>Array.from({length:n},(_,v)=>Math.abs(u-v)===1));
 function ring(M,u,v){function walk(x,visited,k){if(k===0)return x===v;if(x===v)return false;for(let w=0;w<n;w++)if(M[x][w]&&!visited.has(w)){visited.add(w);if(walk(w,visited,k-1))return true;visited.delete(w)}return false}
  return poly.some(k=>k<n&&walk(u,new Set([u]),k))}
 const no=base.map((row,u)=>row.map((_,v)=>ring(base,u,v)));
 for(let i=0;i<packet.evidence.length;i++){
  const C=clauses[packet.required[i]],[reason,x,y]=packet.evidence[i];let ok=false;
  const pos=(u,v)=>Math.abs(u-v)===1||occurs(C,false,"edge",u,v),marked=u=>occurs(C,false,"two",u),high=u=>occurs(C,false,"large",u);
  if(reason==="absent")ok=pos(x,y)&&occurs(C,true,"edge",x,y);
  if(reason==="three")ok=Array.from({length:n},(_,u)=>marked(u)).filter(Boolean).length>2;
  if(reason==="adjacent")ok=pos(x,y)&&marked(x)&&marked(y);
  if(reason==="near")ok=pos(x,y)&&marked(x)&&high(y);
  if(reason==="independent")ok=pos(x,y)&&high(x)&&high(y);
  if(reason==="over"){const neighbors=base.map((_,v)=>pos(x,v)).filter(Boolean).length,cap=marked(x)?2:occurs(C,true,"large",x)?3:n;ok=neighbors>cap}
  if(reason==="short"){const potential=base.map((_,v)=>v!==x&&!occurs(C,true,"edge",x,v)&&!no[x][v]).filter(Boolean).length;ok=occurs(C,false,"covered",x)&&potential<(high(x)?4:occurs(C,true,"two",x)?3:2)}
  if(reason==="cycle"){const a=x[0],b=x[1],graph=base.map((row,u)=>row.map((_,v)=>pos(u,v)));
    ok=pos(a,b)&&ring(graph,a,b);
    if(checkEvents){for(let k=0;k<x.length;k++)if(!pos(x[k],x[(k+1)%x.length]))throw Error("ring traversal mismatch")}
  }
  if(reason==="expose"){const path=[...y,x];ok=occurs(C,true,"covered",x)&&path.length===n
    &&new Set(path).size===n&&path.every((v,j)=>v>=0&&v<n&&Number.isInteger(v)&&(!j||pos(path[j-1],v)))}
  if(reason==="outside"){
   const f=y,x0=x,graph=base.map((row,u)=>row.map((_,v)=>pos(u,v)));
   ok=occurs(C,true,"covered",x0)&&f.length===n-1&&f.at(-1)===x0
      &&new Set(f).size===f.length&&f.every((v,i)=>Number.isInteger(v)&&v>=0&&v<n&&(!i||graph[f[i-1]][v]));
   if(ok){const aug=graph.map((row,v)=>[...row,v===x0]);aug.push(Array.from({length:n+1},(_,v)=>v===x0));
     function hasForbidden(v){function dfs(k,i,used){if(!k)return i===v;if(i===v)return false;for(let j=0;j<=n;j++)
       if(aug[i][j]&&!used.has(j)){used.add(j);if(dfs(k-1,j,used))return true;used.delete(j)}return false}
       return [3,7,15].some(k=>dfs(k,n,new Set([n])))}
     ok=f.every(v=>v===x0||hasForbidden(v))}
  }
  if(!ok)throw Error("reject graph proof "+n+" "+i+" "+reason);frequency[reason]=(frequency[reason]??0)+1
 }
 return frequency
}
function emitResolution(order,p,n){
 const width=Math.max(1,Math.ceil(Math.log2(2*n+2))),hw=Math.max(1,Math.ceil(Math.log2(p.base+p.used+1)));
 const pack=(ns,w)=>ns.reduceRight((x,v)=>(x<<BigInt(w))|BigInt(v),0n);
 function word(ns,w){const x=(pack(ns,w)<<8n)|BigInt(ns.length);if(ns.length>255)throw Error("chunk length overflow");return "0x"+x.toString(16)}
 function encodeClause(c){return word(c.map(x=>2*Math.abs(x)+(x<0?1:0)),width)}
 const clauses=p.physical.concat(p.rows.map(q=>q.clause)),hints=p.rows.map(q=>word(q.hints,hw));
 function table(name,ns){const out=[];const block=24,groups=[];
  for(let j=0;j<ns.length;j+=block){const id=Math.floor(j/block);groups.push(name+id);out.push("private def "+name+id+" : Array Nat := #["+ns.slice(j,j+block).join(",")+"]")}
  function lane(lo,hi){if(hi-lo===1)return groups[lo];const mid=(lo+hi)>>1;return "(if k < "+mid+" then "+lane(lo,mid)+" else "+lane(mid,hi)+")"}
  out.push("private def "+name+" (i : Nat) : Nat :=");if(groups.length>1){out.push("  let k := i/"+block);out.push("  "+lane(0,groups.length)+"[i%"+block+"]?.getD 0")}else out.push("  "+groups[0]+"[i]?.getD 0");return out.join("\n")
 }
 const src=["import Resolution","","namespace W9061608.GraphResolution.Hamilton"+order,"",table("clauses",clauses.map(encodeClause)),"",table("hints",hints),"",
 `private def unpack (width : Nat) : Nat → Nat → List Nat\n  | 0, _ => []\n  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)`,
 `private def db (i : Nat) : Clause :=\n  let c := clauses i\n  (unpack ${width} (c%256) (c>>>8)).map literal`,
 `private def hintsAt (i : Nat) : List Nat :=\n  let h := hints (i-${p.base})\n  unpack ${hw} (h%256) (h>>>8)`,
 `set_option maxRecDepth 262144 in\nset_option maxHeartbeats 0 in\nprivate theorem audited : audit db hintsAt ${p.base} ${clauses.length-1} = true := by\n  decide +kernel`,
 `theorem incompatible (σ : Nat → Bool) (initial : ∀ i < ${p.base}, Satisfies σ (db i)) : False :=\n  refutation db hintsAt ${p.base} ${clauses.length-1} (by decide +kernel) audited σ initial`,
 `end W9061608.GraphResolution.Hamilton${order}`,""].join("\n\n");
 return src
}
function markModule(n,packet,graph,decode){
 const type=["absent","three","adjacent","near","independent","over","short","cycle","expose","outside"];
 const codes=graph.evidence.map(([reason,u=0,v=0])=>{
  if(reason==="cycle"){v=u[1];u=u[0]}
  let top=(reason==="expose"||reason==="outside")?v.reduceRight((a,l)=>(a<<5n)+BigInt(l),0n):BigInt(v);
  return "0x"+((top<<9n)+BigInt(16*u+type.indexOf(reason))).toString(16)
 });
 const blocks=[];const lists=[];for(let i=0;i<codes.length;i+=24){const name="marks"+blocks.length;blocks.push(name);
  lists.push("private def "+name+" : Array Nat := #["+codes.slice(i,i+24).join(",")+"]")}
 function group(lo,hi){if(hi-lo===1)return blocks[lo];const mid=(lo+hi)>>1;return "(if k < "+mid+" then "+group(lo,mid)+" else "+group(mid,hi)+")"}
 const fs=graph.features.map(([k,u,v])=>k==="unused"?".unused":k==="edge"?".edge "+u+" "+v:"."+({large:"high",two:"two",covered:"covered"}[k])+" "+u);
 const ns="W9061608.GraphResolution.Exposed"+n;
 const source=emitResolution(n,packet,decode.variables).replaceAll("W9061608.GraphResolution.Hamilton"+n,ns).replace("import Resolution","import ExtendedGeometry");
 return [source,"namespace "+ns,"open W9061608.GraphResolution.ExtendedGeometry",
  "private def alphabet : Array Feature := #["+fs.join(",")+"]",
  "private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused",...lists,
  "private def why (i : Nat) : Reason "+n+" :=\n  let k := i/24\n  let raw := "+group(0,blocks.length)+"[i%24]?.getD 0\n  let u : Fin "+n+" := ⟨((raw/16)%32)%"+n+",Nat.mod_lt _ (by decide)⟩\n  let v : Fin "+n+" := ⟨((raw/512)%32)%"+n+",Nat.mod_lt _ (by decide)⟩\n  match raw%16 with\n  | 0 => .absent u v\n  | 1 => .three\n  | 2 => .adjacent u v\n  | 3 => .near u v\n  | 4 => .independent u v\n  | 5 => .over u\n  | 6 => .short u\n  | 7 => .cycle u v\n  | 8 => .expose u (unpack 5 "+(n-1)+" (raw/512))\n  | _ => .outside u (unpack 5 "+(n-1)+" (raw/512))",
  "set_option maxRecDepth 262144 in\nset_option maxHeartbeats 0 in\nprivate theorem rules_checked : checkBase "+n+" "+packet.base+" decode db why = true := by\n  decide +kernel",
  "theorem graph_obstruction : LongestObstruction "+n+" := by\n  intro V _ G _ real z a b rules maximal\n  exact exclude_path G real z rules maximal decode db hintsAt why "+packet.base+" "+(packet.base+packet.used-1)+" (by decide +kernel) rules_checked audited",
  "end "+ns,""].join("\n\n");
}
function produce(n,z){
 const q=exposedCnf(n,21);q.clauses=z.packet.physical;
 const ids=q.clauses.map((_,i)=>i);
 const g=graphReasons(q,ids,powerCycles),verified=verifyReasons(q,q.clauses,g,true);
 if(JSON.stringify(verified)!==JSON.stringify(g.hist))throw Error("geometric replay differs");
 const source=markModule(n,z.packet,g,q);return {hist:g.hist,source}
}

function pivots(packet,variables){
 const clauses=packet.physical.concat(packet.rows.map(r=>r.clause));
 const masks=clauses.map(c=>{let p=0n,q=0n;for(const l of c){const v=1n<<BigInt(Math.abs(l));if(l>0)p|=v;else q|=v}return [p,q]});
 const proof=[],stats={rows:packet.rows.length,hints:0,positive:0,negative:0,conflicts:0,scan_literals:0,bitset_tests:0};
 for(const [offset,line] of packet.rows.entries()){
  const id=packet.base+offset,as=new Int8Array(variables+1),steps=[];
  for(const l of line.clause){if(as[Math.abs(l)])throw Error("repeated premise");as[Math.abs(l)]=-Math.sign(l)}
  let ended=false;
  for(const j of line.hints){if(j>=id||ended)throw Error("bad row order");let x=0,hits=0;
   for(const l of clauses[j]){stats.scan_literals++;const t=as[Math.abs(l)]*Math.sign(l);if(t>0)throw Error("satisfied clause");if(t===0){x=l;hits++}}
   if(hits>1)throw Error("not unit");
   if(!hits){steps.push([j,0]);ended=true;stats.conflicts++}
   else{steps.push([j,x]);as[Math.abs(x)]=Math.sign(x);if(x>0)stats.positive++;else stats.negative++}stats.hints++
  }
  if(!ended)throw Error("missing conflict");
  // Independent replay by bitwise difference, without reading any literal list.
  let [neg,pos]=masks[id];for(const [j,x] of steps){const [a,b]=masks[j];const left=a&~neg,right=b&~pos;stats.bitset_tests+=2;
   if(x===0){if(left||right)throw Error("false empty")}else{const bit=1n<<BigInt(Math.abs(x));
     if(x>0){if(left!==bit||right!==0n)throw Error("false positive");pos|=bit}
     else{if(right!==bit||left!==0n)throw Error("false negative");neg|=bit}}
  }
  proof.push(steps)
 }
 if(masks.at(-1)[0]||masks.at(-1)[1])throw Error("nonempty conclusion");return {proof,stats}
}

function verifiedFirstChord(n,j,opts={}){
 const z=incrementalExposures(n,n+4,{firstChord:j,proof:true,width:3,limit:opts.limit??110000,models:opts.models??2400});
 if(!z.packet)return z;
 const p=z.packet,q=exposedCnf(n,n+4),caseUnits=new Set(z.report.assumptions);
 q.clauses=p.physical;const geometric=[],assumed=[];
 for(let i=0;i<q.clauses.length;i++){const c=q.clauses[i];if(c.length===1&&caseUnits.has(c[0]))assumed.push(i);else geometric.push(i)}
 const g=graphReasons(q,geometric,powerCycles),checked=verifyReasons(q,q.clauses,g,true);
 if(JSON.stringify(checked)!==JSON.stringify(g.hist))throw Error("invalid physical replay");
 const verified=pivots(p,q.variables).stats;
 if(geometric.length+assumed.length!==p.base||verified.hints!==p.hints)throw Error("missing clauses");
 const report={...z.report,physical:geometric.length,assumptions_used:assumed.map(i=>q.clauses[i][0]),graph_reasons:g.hist,bitset:verified};
 return opts.full?{report,packet:p,assumed,evidence:g.evidence,geometric}:report
}
function branchModule(n,j,z){
 const p=z.packet,board=exposedCnf(n,n+4);board.clauses=p.physical;const order=z.geometric;
 const coords=Array.from({length:n-2},(_,i)=>i+2).filter(v=>![3,7,15].includes(v));
 const choices=coords.map(v=>board.edges[0][v]),index=j===0?choices.length:coords.indexOf(j);
 if(index<0)throw Error("inadmissible chord index");
 const cond=choices.slice(0,index).map(x=>-x);if(index<choices.length)cond.push(choices[index]);
 if(JSON.stringify(cond)!==JSON.stringify(z.report.assumptions))throw Error("partition definition mismatch");
 const ns="W9061608.GraphResolution.Cases"+n,branch=ns+".B"+j,model="Model"+n;
 const geometry=graphReasons(board,order,powerCycles),verified=verifyReasons(board,board.clauses,geometry,true);
 if(JSON.stringify(verified)!==JSON.stringify(geometry.hist))throw Error("geometric mismatch");
 const units=pivots(p,board.variables),variableWidth=Math.ceil(Math.log2(2*board.variables+2));
 const rowWidth=Math.ceil(Math.log2(p.base+p.used+1));
 const pack=(xs,w)=>xs.reduceRight((v,x)=>(v<<BigInt(w))+BigInt(x),0n);
 function encode(xs,w){if(xs.length>=256)throw Error("too many literals");return "0x"+((pack(xs,w)<<8n)+BigInt(xs.length)).toString(16)}
 function table(name,rows){const blocks=[],out=[];
  for(let i=0;i<rows.length;i+=24){const k=name+blocks.length;out.push("private def "+k+" : Array Nat := #["+rows.slice(i,i+24).join(",")+"]");blocks.push(k)}
  function find(lo,hi){if(hi-lo===1)return blocks[lo];const mid=(lo+hi)>>1;return "(if k < "+mid+" then "+find(lo,mid)+" else "+find(mid,hi)+")"}
  out.push("private def "+name+" (i : Nat) : Nat :="+(blocks.length===1?" "+blocks[0]+"[i]?.getD 0":"\n  let k := i/24\n  "+find(0,blocks.length)+"[i%24]?.getD 0"));return out.join("\n")
 }
 const clauses=p.physical.concat(p.rows.map(r=>r.clause)),clauseWords=clauses.map(c=>encode(c.map(l=>2*Math.abs(l)+(l<0?1:0)),variableWidth));
 const hintWords=units.proof.map(xs=>encode(xs.map(([j,x])=>(BigInt(j)<<BigInt(variableWidth))+BigInt(2*Math.abs(x)+(x<0?1:0))),variableWidth+rowWidth));
 const types=["absent","three","adjacent","near","independent","over","short","cycle","expose","outside"];
 const evidence=Array(p.base);order.forEach((i,k)=>evidence[i]=geometry.evidence[k]);z.assumed.forEach(i=>evidence[i]=["case",p.physical[i][0]]);
 const why=evidence.map(([kind,u=0,v=0])=>{if(kind==="case")return "0x"+(10+16*(2*Math.abs(u)+(u<0?1:0))).toString(16);if(kind==="cycle"){v=u[1];u=u[0]}
  const arg=(kind==="expose"||kind==="outside")?pack(v,5):BigInt(v);return "0x"+((arg<<9n)+BigInt(16*u+types.indexOf(kind))).toString(16)});
 const fs=geometry.features.map(([k,u,v])=>k==="unused"?".unused":k==="edge"?".edge "+u+" "+v:"."+({large:"high",two:"two",covered:"covered"}[k])+" "+u);
 const common=["import EndpointCases","namespace "+ns,"open W9061608.GraphResolution.ExtendedGeometry","def alphabet : Array Feature := #["+fs.join(",")+"]","def decode (i : Nat) : Feature := alphabet[i]?.getD .unused","def choices : List Nat := ["+choices.join(",")+"]","end "+ns,""].join("\n\n");
 const header=["import "+model,"namespace "+branch,"open W9061608.GraphResolution.ExtendedGeometry",
  table("clauseWords",clauseWords),table("steps",hintWords),table("witnesses",why),
  "private def unpack (width : Nat) : Nat → Nat → List Nat\n  | 0, _ => []\n  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)",
  "private def db (i : Nat) : Clause :=\n  let c := clauseWords i\n  (unpack "+variableWidth+" (c%256) (c>>>8)).map literal",
  "private def decodeStep (raw : Nat) : Masks.Step :=\n  let row := raw >>> "+variableWidth+"\n  let pivot := raw % "+(2**variableWidth)+"\n  if pivot = 0 then .clash row else if pivot%2 = 0 then .positive row (pivot/2) else .negative row (pivot/2)",
  "private def hint (i : Nat) : List Masks.Step :=\n  let word := steps (i-"+p.base+")\n  (unpack "+(variableWidth+rowWidth)+" (word%256) (word>>>8)).map decodeStep",
  "private def why (i : Nat) : EndpointCases.Justification "+n+" :=\n  let raw := witnesses i\n  let u : Fin "+n+" := ⟨(raw/16%32)%"+n+",Nat.mod_lt _ (by decide)⟩\n  let v : Fin "+n+" := ⟨(raw/512%32)%"+n+",Nat.mod_lt _ (by decide)⟩\n  match raw%16 with\n  | 0 => .graph (.absent u v)\n  | 1 => .graph (.three)\n  | 2 => .graph (.adjacent u v)\n  | 3 => .graph (.near u v)\n  | 4 => .graph (.independent u v)\n  | 5 => .graph (.over u)\n  | 6 => .graph (.short u)\n  | 7 => .graph (.cycle u v)\n  | 8 => .graph (.expose u (unpack 5 "+(n-1)+" (raw/512)))\n  | 9 => .graph (.outside u (unpack 5 "+(n-1)+" (raw/512)))\n  | _ => .assumption (literal (raw/16))",
  "private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices "+index+") ⟨decode,db i⟩",
  "private def checkLogic (i : Nat) : Bool := Masks.checkRow (fun j => Masks.pack (db j)) i (hint i)"];
 function slices(test,start,limit,block){
  const names=[];for(let i=start;i<limit;i+=block){const j=Math.min(i+block,limit),name=test+"Block"+names.length;names.push(name);
   header.push("set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate theorem "+name+" : Masks.RangeTrue "+test+" "+i+" "+j+" :=\n  Masks.of_slice (test := "+test+") (first := "+i+") (count := "+(j-i)+") (by decide +kernel)")}
  function join(lo,hi){if(hi-lo===1)return names[lo];const mid=(lo+hi)>>1;return "(Masks.join "+join(lo,mid)+" "+join(mid,hi)+")"}return join(0,names.length)
 }
 const geo=slices("checkGeometry",0,p.base,32),logic=slices("checkLogic",p.base,clauses.length,36);
 header.push("theorem branch_excluded : EndpointCases.NoBranch "+n+" decode choices "+index+" :=\n  EndpointCases.branch_from_blocks decode choices "+index+" db hint why "+p.base+" "+(clauses.length-1)+" (by decide +kernel)\n    "+geo+"\n    "+logic,"end "+branch,"");
 return {common,source:header.join("\n\n"),stats:units.stats,geometry:verified,blocks:[Math.ceil(p.base/32),Math.ceil(p.used/36)]}
}
function combineBranches(n){
 const coords=Array.from({length:n-2},(_,i)=>i+2).filter(v=>![3,7,15].includes(v)),ordered=[...coords,0],ns="W9061608.GraphResolution.Cases"+n;
 return ordered.map(j=>"import Case"+n+"_"+j).join("\n")+"\n\nnamespace "+ns+"\nopen W9061608.GraphResolution.ExtendedGeometry\n\n"+
  "theorem longest_obstruction : LongestObstruction "+n+" := by\n  apply EndpointCases.combine decode choices\n  intro k less\n  change k ≤ "+coords.length+" at less\n  interval_cases k\n"+
  ordered.map(j=>"  · exact @B"+j+".branch_excluded").join("\n")+"\n\nend "+ns+"\n"
}

const [arg,which,out]=process.argv.slice(2),n=Number(arg),j=Number(which);
if(!out||!Number.isInteger(n)||n<3||n>21)throw Error('usage: node emit.mjs ORDER FIRST_CHORD_OR_ZERO DIRECTORY');
const c=verifiedFirstChord(n,j,{full:true,limit:250000,models:6000});if(!c.packet)throw Error('no formula refutation');
const p=branchModule(n,j,c);writeFileSync(join(out,'Model'+n+'.lean'),p.common);writeFileSync(join(out,'Case'+n+'_'+j+'.lean'),p.source);writeFileSync(join(out,'Complete'+n+'.lean'),combineBranches(n));
