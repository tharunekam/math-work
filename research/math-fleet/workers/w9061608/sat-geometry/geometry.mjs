import {writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function graphCnf(n){
 if(!Number.isInteger(n)||n<3||n>21)throw Error("graph order");
 const clauses=[],edge=Array.from({length:n},()=>Array(n).fill(0));let count=0;
 for(let v=1;v<n;v++)for(let u=0;u<v;u++)edge[u][v]=edge[v][u]=++count;
 const truth=++count;clauses.push([truth]);
 function clause(ls){if(ls.includes(truth)||ls.some(l=>ls.includes(-l)))return;clauses.push([...new Set(ls.filter(l=>l!==-truth))])}
 function and(a,b){if(a===truth)return b;if(b===truth)return a;if(a===-truth||b===-truth||a===-b)return -truth;if(a===b)return a;
  const x=++count;clause([-x,a]);clause([-x,b]);clause([x,-a,-b]);return x}
 function or(a,b){return -and(-a,-b)}
 function thresholds(lits,k){let row=Array(k+1).fill(-truth);row[0]=truth;
  for(const lit of lits){const old=row;row=old.slice();for(let t=1;t<=k;t++)row[t]=or(old[t],and(lit,old[t-1]))}return row}
 const path=e=>{for(let u=1;u<n;u++)if(edge[u-1][u]===Math.abs(e))return true;return false};
 function forbidCycle(xs){
  if(![4,8,16].includes(xs.length)||new Set(xs).size!==xs.length||xs.some(v=>v<0||v>=n))throw Error("invalid power cycle");
  const literals=xs.map((u,j)=>-edge[u][xs[(j+1)%xs.length]]).filter(x=>!path(x));clause(literals)
 }
 for(let i=1;i<n;i++)clause([edge[i-1][i]]);
 const d2=[],high=[];
 for(let u=0;u<n;u++){const fixed=(u>0?1:0)+(u+1<n?1:0),extra=edge[u].filter((lit,v)=>lit&&Math.abs(v-u)>1);
  const ts=thresholds(extra,4-fixed),d=k=>k<=fixed?truth:ts[k-fixed];
  clause([d(2)]);d2.push(-d(3));high.push(d(4))}
 clause([-thresholds(d2,3)[3]]);
 for(let v=1;v<n;v++)for(let u=0;u<v;u++){const g=-edge[u][v];clause([g,-d2[u],-d2[v]]);clause([g,-high[u],-high[v]]);clause([g,-d2[u],-high[v]]);clause([g,-d2[v],-high[u]])}
 const before=clauses.length;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){forbidCycle([a,b,c,d]);forbidCycle([a,b,d,c]);forbidCycle([a,c,b,d])}
 // A single additional edge closes each of these paths.
 for(const length of [8,16])for(let a=0;a+length<=n;a++)forbidCycle(Array.from({length},(_,i)=>a+i));
 return {order:n,variables:count,edges:edge,d2,high,clauses,structural_clauses:before}
}

function directCnf(n){
 if(!Number.isInteger(n)||n<3||n>21)throw Error("graph order");
 const clauses=[],edge=Array.from({length:n},()=>Array(n).fill(0));
 let count=0;for(let v=1;v<n;v++)for(let u=0;u<v;u++)edge[u][v]=edge[v][u]=++count;
 const d2=Array.from({length:n},()=>++count),high=Array.from({length:n},()=>++count);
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
  atLeast(xs,2-fixed);atLeast(xs,3-fixed,[d2[i]]);atMost(xs,2-fixed,[-d2[i]]);
  atMost(xs,3-fixed,[high[i]]);atLeast(xs,4-fixed,[-high[i]]);
 }
 atMost(d2,2);
 for(let v=1;v<n;v++)for(let u=0;u<v;u++){if(fixedForbidden(u,v))continue;
  const g=Math.abs(v-u)===1?[]:[-edge[u][v]];clauses.push([...g,-d2[u],-d2[v]],[...g,-high[u],-high[v]],[...g,-d2[u],-high[v]],[...g,-d2[v],-high[u]])}
 const before=clauses.length;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
  for(const p of [[a,b,c,d],[a,b,d,c],[a,c,b,d]]){let fixed=false;const lits=[];for(let j=0;j<4;j++){
   const u=p[j],v=p[(j+1)%4];if(fixedForbidden(u,v))fixed=true;else if(Math.abs(v-u)>1)lits.push(-edge[u][v])}if(!fixed)clauses.push(lits)}
 }
 return {order:n,variables:count,edges:edge,d2,high,clauses,structural_clauses:before}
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
function graphReasons(cnf,required,find){
 const n=cnf.order,features=[["unused",-1,-1]],hist={},evidence=[];
 for(let v=1;v<n;v++)for(let u=0;u<v;u++)features[cnf.edges[u][v]]=["edge",u,v];
 for(let i=0;i<n;i++){features[cnf.d2[i]]=["two",i];features[cnf.high[i]]=["large",i]}
 const bits=m=>{let s=0;for(;m;m&=m-1)s++;return s},which=m=>31-Math.clz32(m&-m);
 const spine=Array.from({length:n},(_,i)=>(i?1<<(i-1):0)|(i+1<n?1<<(i+1):0));
 const fixed=Array.from({length:n},(_,i)=>{let a=1<<i;for(let v=0;v<n;v++)if([3,7,15].includes(Math.abs(i-v)))a|=1<<v;return a});
 function reason(c){
  const E=spine.slice(),missing=Array(n).fill(0);let two=0,ordinary=0,large=0,small=0;
  for(const lit of c){const f=features[Math.abs(lit)];if(!f)throw Error("untranslated aux variable");const [kind,u,v]=f,truth=lit<0;
   if(kind==='edge'){const rows=truth?E:missing;rows[u]|=1<<v;rows[v]|=1<<u}
   else if(kind==='two'){if(truth)two|=1<<u;else ordinary|=1<<u}
   else if(kind==='large'){if(truth)large|=1<<u;else small|=1<<u}else throw Error("invalid vertex variable")
  }
  for(let u=0;u<n;u++){if(E[u]&missing[u])return ["absent",u,which(E[u]&missing[u])]}
  if(bits(two)>2)return ["three"];
  for(let u=0;u<n;u++){if(two&(1<<u)){if(E[u]&two)return ["adjacent",u,which(E[u]&two)];if(E[u]&large)return ["near",u,which(E[u]&large)]}
   if((large&(1<<u))&&(E[u]&large))return ["independent",u,which(E[u]&large)]}
  for(let u=0;u<n;u++){
   const floor=(large&(1<<u))?4:(ordinary&(1<<u))?3:2;
   const cap=(two&(1<<u))?2:(small&(1<<u))?3:n;
   if(bits(E[u])>cap)return ["over",u];if(n-bits(missing[u]|fixed[u])<floor)return ["short",u]
  }
  const cycle=find(E,1)[0];
  if(cycle){for(let i=0;i<cycle.length;i++){const u=cycle[i],v=cycle[(i+1)%cycle.length];if(!(E[u]&(1<<v)))throw Error("missing physical edge")}
   return ["cycle",cycle]
  }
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
  if(reason==="short"){const potential=base.map((_,v)=>v!==x&&!occurs(C,true,"edge",x,v)&&!no[x][v]).filter(Boolean).length;ok=potential<(high(x)?4:occurs(C,true,"two",x)?3:2)}
  if(reason==="cycle"){const a=x[0],b=x[1],graph=base.map((row,u)=>row.map((_,v)=>pos(u,v)));
    ok=pos(a,b)&&ring(graph,a,b);
    if(checkEvents){for(let k=0;k<x.length;k++)if(!pos(x[k],x[(k+1)%x.length]))throw Error("ring traversal mismatch")}
  }
  if(!ok)throw Error("reject graph proof "+n+" "+i+" "+reason);frequency[reason]=(frequency[reason]??0)+1
 }
 return frequency
}
function geometricModule(n,numeric,geo){
 const pack=(r,w)=>r.reduceRight((x,v)=>(x<<BigInt(w))+BigInt(v),0n);
 const type=["absent","three","adjacent","near","independent","over","short","cycle"];const codes=geo.evidence.map(item=>{let [name,u=0,v=0]=item;if(name==="cycle"){v=u[1];u=u[0]}return type.indexOf(name)+8*(u+32*v)});
 const pages=[];for(let i=0;i<codes.length;i+=16)pages.push("0x"+pack(codes.slice(i,i+16),13).toString(16));
 const base=geo.required.length;const rowStop=numeric.match(/private theorem audited : audit db hintsAt \d+ (\d+) = true/)[1];
 const features=geo.features.map(([k,u,v])=>k==="unused"?".unused":k==="edge"?".edge "+u+" "+v:"."+({two:"two",large:"high"}[k])+" "+u);
 return numeric.replace(/^import Resolution/,"import Geometry")+`
namespace W9061608.GraphResolution.Hamilton${n}
open W9061608.GraphResolution.Geometry

private def alphabet : Array Feature := #[${features.join(",")}]
private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused
private def pages : Array Nat := #[${pages.join(",")}]
private def why (i : Nat) : Reason ${n} :=
  let raw := ((pages[i/16]?.getD 0) >>> (13*(i%16))) % 8192
  let u : Fin ${n} := ⟨((raw/8)%32)%${n},Nat.mod_lt _ (by decide)⟩
  let v : Fin ${n} := ⟨((raw/256)%32)%${n},Nat.mod_lt _ (by decide)⟩
  match raw%8 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | _ => .cycle u v

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem rules_checked : checkBase ${n} ${base} decode db why = true := by
  decide +kernel

theorem graph_obstruction : SpanningObstruction ${n} := by
  intro V _ G _ real z a b rules spans
  exact exclude_path G real z rules spans decode db hintsAt why ${base} ${rowStop} (by decide +kernel) rules_checked audited

end W9061608.GraphResolution.Hamilton${n}
`
}
const [which,target]=process.argv.slice(2),n=Number(which);
if(!target||!Number.isInteger(n)||n<3||n>21)throw Error('usage: node geometry.mjs ORDER OUTPUT');
const z=closeWithCycles(n,directCnf,pathChordCuts,powerCycles,cdcl,{cycles:128});
const rup=certifyRup(z.cnf.clauses,z.proof,z.cnf.variables);
replayRup(rup,z.cnf.variables);
const g=graphReasons(z.cnf,rup.axioms,powerCycles);
const physical=verifyReasons(z.cnf,z.cnf.clauses,g,true);
const source=geometricModule(n,emitResolution(n,rup,z.cnf.variables),g);
writeFileSync(target,source);
console.log(JSON.stringify({order:n,base:rup.base,derived:rup.used,hints:rup.hints,physical,bytes:Buffer.byteLength(source)}));
