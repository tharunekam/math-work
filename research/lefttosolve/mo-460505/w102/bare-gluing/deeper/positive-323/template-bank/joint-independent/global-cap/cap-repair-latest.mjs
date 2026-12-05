import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
const read=p=>JSON.parse(readFileSync(p,'utf8'));
function readInputs(pos){
  const bank=join(pos,'template-bank'),dir=join(bank,'joint-independent','global-cap'),short=join(pos,'short-domain');
  return {root:read(join(pos,'nonvector-plane-1','translated-line-search','input.json')),
    cross:read(join(bank,'joint-independent','verified-native-overlap.json')),
    masks:['nonvector','bose','pencil','symmetric','implication','conditional'].map(n=>read(join(short,n+'-forbidden-sums.json'))).concat(read(join(short,'signed-singleton-union.json'))),
    clauseRows:[...read(join(bank,'forbidden-conjunctions.json')).clauses,...read(join(bank,'minimized-deeper-bank.json')).forbidden_conjunctions,
      ...read(join(bank,'case-1392-sparse.json')).forbidden_conjunctions,...read(join(dir,'strong-four-host-clauses.json')).clauses,
      read(join(dir,'four-portable-clause.json')),...read(join(dir,'conditioned-root-66-closure.json')).wide_replay.clauses]};
}
function buildModel(input, inflate) {
  const V=2187, A=new Uint16Array(V*V), neg=new Uint16Array(V), rep=new Uint16Array(V);
  for(let a=0;a<V;a++)for(let b=0;b<V;b++)A[a*V+b]=3*A[Math.floor(a/3)*V+Math.floor(b/3)]+(a+b)%3;
  const plus=(a,b)=>A[a*V+b];for(let a=0;a<V;a++){neg[a]=plus(a,a);rep[a]=Math.min(a,neg[a]);}
  const minus=(a,b)=>plus(a,neg[b]),pg=[];for(let a=1;a<V;a++)if(rep[a]===a)pg.push(a);
  const rest=(a,b)=>[rep[plus(a,b)],rep[minus(a,b)]],line=(a,b)=>[a,b,...rest(a,b)];
  const need=(v,msg)=>{if(!v)throw Error(msg)};
  const rec=input.root.catalogue,enc=r=>r.reduce((a,b)=>3*a+b,0);
  const bose=rec.rows.flatMap(r=>[0,1,2].map(k=>3*enc(r)+k));
  const realized=new Set;for(const a of bose)for(const b of bose)if(a!==b)realized.add(rep[minus(a,b)]);
  const native=[],fixedNS=new Set,base=new Int16Array(V).fill(-1);base[1]=0;
  for(const [i,j,k] of rec.specification){
    const a=3*enc(rec.rows[i])+rec.phases[i],b=3*enc(rec.rows[j])+rec.phases[j],c=3*enc(rec.rows[k])+(rec.phases[k]+1)%3;
    const s=plus(a,plus(b,c)),h=rep[s],arms=[rep[minus(a,b)],rep[minus(a,c)],rep[minus(b,c)]];
    const G=[...arms,h];for(const r of G){need(!fixedNS.has(r),'Overlapping initial supports');fixedNS.add(r);}
    for(const r of arms)base[r]=s;native.push({G,h,s,arms});
  }
  const union=new Uint8Array(Math.ceil(V*V/8));
  for(const m of input.masks){const raw=inflate(m.bitmask_zlib_base64);need(raw.length===union.length,'Mask length');
    for(let i=0;i<raw.length;i++)union[i]|=raw[i];}
  for(const r of [750,778,806]){let k=r*V+28;union[k>>3]|=1<<(k%8);}
  let total=0;for(const b of union){let v=b;while(v){total++;v&=v-1;}}
  need(total===394577,'Wrong forbidden cell union '+total);
  const isBlocked=(r,s)=>{const k=r*V+s;return (union[k>>3]>>(k%8))&1;};
  const noShort=new Set([...input.root.certified_nonshort,52]);
  const clauses=new Map;for(const row of input.clauseRows){
    const c=row.required_extra_projective_defects.map(([r,s])=>r*V+s).sort((a,b)=>a-b);
    clauses.set(c.join(','),c);}
  need(clauses.size===157,'Wrong clause count '+clauses.size);
  const keys=[...new Set([...clauses.values()].flat())],keysMap=new Map(keys.map((k,i)=>[k,1n<<BigInt(i)]));
  const ruleMasks=[...clauses.values()].map(c=>c.reduce((v,k)=>v|keysMap.get(k),0n));
  const options=[],byId=[],geometry=[];
  for(const [i,{G,h,arms}] of native.entries()){
    const gs=new Set(G),raw=[];
    for(const a of pg){
      if(gs.has(a))continue;
      const H=[...G,a,...G.flatMap(r=>rest(a,r))];
      need(new Set(H).size===13,'Host is not a projective plane');
      if(H.some(r=>!gs.has(r)&&(fixedNS.has(r)||realized.has(r))))continue;
      for(const v of arms)raw.push({v,a,H});
    }
    raw.sort((p,q)=>p.v-q.v||p.a-q.a);
    const cross=input.cross.per_orbit[i],body=inflate(cross.signed_masks.survives_all_three);
    need(cross.counts.signed_domain===4*raw.length,'Canonical signed enumeration differs');
    const shape=[],index=new Map,complete=new Map;
    for(let z=0;z<raw.length;z++){
      const {v,a,H}=raw[z],one=[h,...rest(h,a)],two=[a,...rest(a,v)],ASet=new Set([...G,...one,...two]);
      const ns=[...ASet].filter(x=>!gs.has(x)),ss=H.filter(x=>!ASet.has(x));
      need(ss.length===4&&ns.length===5,'Wrong host partition');
      const l={i,z,v,a,H,one,two,ns,ss,orient:[]};complete.set(v*V+a,l);
      if(ss.some(r=>noShort.has(r)||isBlocked(r,0)))continue;
      for(let k=0;k<4;k++){
        let bit=4*z+k;if(!((body[bit>>3]>>(bit%8))&1))continue;
        let sa=k>>1,sv=k&1,u=sa?neg[a]:a,w=sv?neg[v]:v;
        if(one.some(r=>isBlocked(r,u))||two.some(r=>isBlocked(r,w)))continue;
        const fs=[...one.map(r=>r*V+u),...two.map(r=>r*V+w),...ss.map(r=>r*V)];
        let sig=0n;for(const f of fs)sig|=keysMap.get(f)||0n;
        if(sig&&ruleMasks.some(m=>(m&sig)===m))continue;
        const o={id:bit+1,sa,sv,sig,checks:sig?ruleMasks.filter(m=>(m&sig)!==0n):[]};l.orient.push(o);index.set(o.id,{s:l,o});
      }
      if(l.orient.length)shape.push(l);
    }
    options.push(shape);byId.push(index);geometry.push(complete);
  }
  const free=(s,ns,sh)=>s.ns.every(r=>!ns[r]&&!sh[r])&&s.ss.every(r=>!ns[r]);
  const ok=(o,rules)=>!o.sig||o.checks.every(m=>((rules|o.sig)&m)!==m);
  function state(pack){
    const ns=new Uint8Array(V),sh=new Uint8Array(V);for(const r of fixedNS)ns[r]=1;sh[1]=1;let sig=0n;
    for(const {s,o} of pack){need(free(s,ns,sh)&&ok(o,sig),'Incompatible selected host');for(const r of s.ns)ns[r]=1;for(const r of s.ss)sh[r]=1;sig|=o.sig;}
    const shorts=pg.filter(r=>sh[r]),counts=new Uint16Array(V);
    for(let i=0;i<shorts.length;i++)for(let j=0;j<i;j++){const [a,b]=rest(shorts[i],shorts[j]);counts[a]++;counts[b]++;}
    let C=0;for(const r of shorts)C+=counts[r];need(C%3===0,'Collinear triple consistency');
    return {ns,sh,sig,shorts,counts,c:C/3};
  }
  function score(t,s){
    const fresh=s.ss.filter(r=>!t.sh[r]);let delta=0;
    for(const r of fresh)delta+=t.counts[r];
    for(let i=0;i<fresh.length;i++)for(let j=0;j<i;j++){const [a,b]=rest(fresh[i],fresh[j]);delta+=Number(t.sh[a])+Number(t.sh[b]);}
    return [t.c+delta,t.shorts.length+fresh.length];
  }
  const physical=pack=>pack.slice().sort((a,b)=>a.s.i-b.s.i).map(({s,o})=>({orbit:s.i,signed_id:o.id,v:s.v,a:s.a,sign_a:o.sa,sign_v:o.sv}));
  return {V,pg,plus,minus,rep,neg,rest,base,native,bose,fixedNS,ruleMasks,options,byId,geometry,free,ok,state,score,physical};
}

function optimize(M, initial, seed, iterations) {
  let a=seed>>>0;const random=()=>{a=(Math.imul(1664525,a)+1013904223)>>>0;return a/4294967296;};
  let pack=initial.map(r=>M.byId[r.orbit].get(r.signed_id));const issue=pack.findIndex(r=>!r);if(issue!==-1)throw Error('Invalid starting support at '+issue);
  const key=x=>x[0]*1000+x[1],measure=p=>{const t=M.state(p);return [t.c,t.shorts.length];};
  let best=pack.slice(),bestScore=measure(best),stalled=0,trace=[],visited=0;
  for(let it=0;it<iterations;it++){
    const old=measure(pack),actions=[];const seen=new Set;
    for(let pos=0;pos<pack.length;pos++){
      const oldAt=pack[pos],others=pack.filter((_,k)=>k!==pos),t=M.state(others);let shelf=[];
      for(const s of M.options[oldAt.s.i]){
        if(s.z===oldAt.s.z||!M.free(s,t.ns,t.sh))continue;
        const live=s.orient.filter(o=>M.ok(o,t.sig));if(!live.length)continue;
        const o=live[Math.floor(random()*live.length)],score=M.score(t,s),cost=key(score);visited++;
        shelf.push({pos,s,o,cost,noise:random(),score});
      }
      shelf.sort((x,y)=>x.cost-y.cost||x.noise-y.noise);actions.push(...shelf.slice(0,3));
    }
    if(!actions.length)break;
    actions.sort((x,y)=>x.cost-y.cost||x.noise-y.noise);
    let chosen=actions[0];
    if(chosen.cost>=key(old)){
      stalled++;
      const ix=Math.min(actions.length,stalled%4===0?24:stalled%3===0?12:4);
      chosen=actions[Math.floor(random()*ix)];
    }else stalled=Math.max(0,stalled-1);
    pack[chosen.pos]={s:chosen.s,o:chosen.o};
    let now=measure(pack);if(key(now)!==chosen.cost)throw Error('Incremental cap score mismatch');
    if(key(now)<key(bestScore)){best=pack.slice();bestScore=now;trace.push([it,...now]);stalled=0;}
    if(!bestScore[0])break;
    if(stalled>15){pack=best.slice();stalled=2;}
  }
  return {sample:323,seed,scheduled_iterations:iterations,substitutions_scored:visited,best:{selected:M.physical(best),collinear_short_triples:bestScore[0],distinct_short_directions:bestScore[1]},objective_improvements:trace,scope:'signed native support and cap relaxation',ambient_solution:false};
}

function repairCore(M, former, seed, maxNodes, holes=[]) {
  let rnd=seed>>>0;const random=()=>{rnd=(Math.imul(rnd,1664525)+1013904223)>>>0;return rnd/4294967296;};
  const locked=[],unfilled=[];
  for(const r of former){const s=M.geometry[r.orbit].get(r.v*M.V+r.a);
    if(holes.includes(r.orbit)||!s.orient.length)unfilled.push(r.orbit);
    else locked.push({r,s,orient:s.orient.slice().sort((x,y)=>(x.id!==r.signed_id)-(y.id!==r.signed_id))});}
  locked.sort((x,y)=>x.orient.length-y.orient.length);let core=null;
  function sign(k,p,sig){if(k===locked.length){core=p;return true;}const row=locked[k];for(const o of row.orient)if(M.ok(o,sig)&&sign(k+1,[...p,{s:row.s,o}],sig|o.sig))return true;return false;}
  if(!sign(0,[],0n))return {failure:'sign-only incompatibility',unfilled};
  let nodes=0,best=null,rank=1e9,widths=[];
  function walk(p,rem){
    if(nodes>=maxNodes)return;nodes++;
    const t=M.state(p);
    if(!rem.length){let cost=t.c*1000+t.shorts.length;if(cost<rank){rank=cost;best=p.slice();}return;}
    let take=null,rows=null;
    for(const i of rem){
      const pool=[];
      for(const s of M.options[i]){
        if(!M.free(s,t.ns,t.sh))continue;const sc=M.score(t,s);
        const signatures=new Set;for(const o of s.orient){if(signatures.has(o.sig)||!M.ok(o,t.sig))continue;signatures.add(o.sig);pool.push({s,o,cost:sc[0]*1000+sc[1],noise:random()});}
      }
      if(!pool.length)return;
      if(!rows||pool.length<rows.length){take=i;rows=pool;}
    }
    if(p.length===core.length)widths.push([take,rows.length]);
    rows.sort((x,y)=>x.cost-y.cost||x.noise-y.noise);
    for(const row of rows){if(nodes>=maxNodes)return;if(row.cost>=rank)continue;walk([...p,row],rem.filter(i=>i!==take));}
  }
  walk(core,unfilled);
  return {unfilled,nodes,widths,exhausted:nodes<maxNodes,best:best?{selected:M.physical(best),collinear_short_triples:Math.floor(rank/1000),distinct_short_directions:rank%1000}:null};
}

function validatePacking(M, rows) {
  if(rows.length!==36||new Set(rows.map(r=>r.orbit)).size!==36)throw Error('Need 36 distinct supports');
  const physical=new Int16Array(M.base),maps=[],pack=[];
  for(const r of rows){
    const entry=M.byId[r.orbit].get(r.signed_id);if(!entry)throw Error('Forbidden orientation');
    const {s,o}=entry;if(s.a!==r.a||s.v!==r.v||o.sa!==r.sign_a||o.sv!==r.sign_v)throw Error('ID mismatch');
    const pairs=[...s.one.map(d=>[d,o.sa?M.neg[s.a]:s.a]),...s.two.map(d=>[d,o.sv?M.neg[s.v]:s.v]),...s.ss.map(d=>[d,0])];
    for(const [d,t] of pairs){if(physical[d]>=0&&physical[d]!==t)throw Error('Signed sum conflict');physical[d]=t;}
    maps.push(s);pack.push(entry);
  }
  let meetings=0,disjoint=0;
  for(let i=0;i<36;i++)for(let j=0;j<i;j++){
    const a=maps[i],b=maps[j],common=a.H.filter(d=>b.H.includes(d));
    if(common.length>1||common.some(r=>!a.ss.includes(r)||!b.ss.includes(r)))throw Error('Physical intersection failure');
    if(common.length)meetings++;else disjoint++;
  }
  function count(points,originOnly){
    const joins=new Int8Array(27*27).fill(-1),idx=new Map(points.map((x,i)=>[x,i]));
    for(let i=0;i<27;i++)for(let j=0;j<i;j++){
      let a=points[i],b=points[j],d=M.rep[M.minus(a,b)],s=physical[d];if(s<0)throw Error('Undefined pair inside a claimed plane');
      let third=M.minus(s,M.plus(a,b));if(!idx.has(third)||third===a||third===b)throw Error('Plane closure failed');
      joins[i*27+j]=joins[j*27+i]=idx.get(third);
    }
    let noncollinear=0,collinear=0;
    for(let i=0;i<(originOnly?1:27);i++)for(let j=i+1;j<27;j++)for(let k=j+1;k<27;k++){
      if(joins[i*27+j]===k){collinear++;continue;}
      const S=[i,j,k];let bits=(1<<i)|(1<<j)|(1<<k);
      for(let b=1;b<S.length&&S.length<27;b++)for(let a=0;a<b;a++){let z=joins[S[b]*27+S[a]];if(!(bits&(1<<z))){bits|=1<<z;S.push(z);}}
      if(S.length!==27)throw Error('Short noncollinear hull');noncollinear++;
    }
    return [collinear,noncollinear];
  }
  let native=0;for(const s of maps){const [a,b]=count([0,...s.H.flatMap(r=>[r,M.neg[r]])],true);if(a!==13||b!==312)throw Error('Missing vector triangles');native+=b;}
  const b=count(M.bose,false);if(b[0]!==117||b[1]!==2808)throw Error('Missing Bose triples');
  const S=M.state(pack),triples=[];
  for(let i=0;i<S.shorts.length;i++)for(let j=i+1;j<S.shorts.length;j++)for(let k=j+1;k<S.shorts.length;k++){
    let a=S.shorts[i],b=S.shorts[j],c=S.shorts[k];
    if(M.rest(a,b).includes(c))triples.push([a,b,c]);
  }
  if(triples.length!==S.c)throw Error('Independent cap count failed');
  return {sample:323,signed_supports:36,rules_satisfied:M.ruleMasks.length,forbidden_cells:394577,
    canonical_projective_directions:[...physical].filter(x=>x>=0).length,
    disjoint_vector_pairs:disjoint,vector_pairs_with_one_shared_short:meetings,
    all_normalized_native_noncollinear_triples:native,all_bose_noncollinear_triples:b[1],
    distinct_short_directions:S.shorts.length,all_collinear_short_triples:triples,cap_satisfied:!triples.length,ambient_solution:false};
}
export {buildModel, optimize, repairCore, validatePacking};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [pos,path,mode,output,seedText,num]=process.argv.slice(2);
  if(!['check','fix','optimize'].includes(mode)||!output)throw Error('Usage: node cap-repair-latest.mjs POS packing.json check|fix|optimize OUTPUT [seed] [iterations-or-nodes]');
  const M=buildModel(readInputs(pos),s=>inflateSync(Buffer.from(s,'base64'))),rows=read(path).best.selected;
  const seed=Number(seedText||3231531);
  const result=mode==='check'?validatePacking(M,rows):mode==='fix'?repairCore(M,rows,seed,Number(num||25000)):optimize(M,rows,seed,Number(num||175));
  writeFileSync(output,JSON.stringify(result)+'\n');
  if(mode==='check')console.log(result.signed_supports+' signed native supports, '+result.all_collinear_short_triples.length+' collinear short triples, '+result.canonical_projective_directions+' assigned directions');
}
