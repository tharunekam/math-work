import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync} from 'node:zlib';
import {buildModel,repairCore,optimize,validatePacking} from './cap-repair-latest.mjs';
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
function restrictToLatest(M,masks,decode,clauses){
 const offset=M.ruleMasks.reduce((x,y)=>x|y,0n).toString(2).length;
 const atom=new Map,rules=clauses.map(c=>c.required_extra_projective_defects.map(([d,t])=>d*2187+t));
 for(const r of rules)for(const f of r)if(!atom.has(f))atom.set(f,1n<<BigInt(offset+atom.size));
 const newRules=rules.map(r=>r.reduce((m,k)=>m|atom.get(k),0n));M.ruleMasks.push(...newRules);
 let total=0;
 for(const [i,all]of M.geometry.entries()){
  const b=decode(masks[i].bitmaps.usable_without_inferred_orbits),opts=[],index=new Map;
  for(const s of all.values()){
   let or=[];for(const o of s.orient){const k=o.id-1;if(!(b[k>>3]&(1<<(k%8))))continue;
    const a=o.sa?M.neg[s.a]:s.a,v=o.sv?M.neg[s.v]:s.v,keys=[...s.one.map(r=>r*2187+a),...s.two.map(r=>r*2187+v),...s.ss.map(r=>r*2187)];
    let sig=0n;for(const f of keys)sig|=atom.get(f)||0n;
    const n={...o,sig:o.sig|sig,checks:[...o.checks,...newRules.filter(m=>(m&sig)!==0n)]};
    if(n.checks.some(m=>(m&n.sig)===m))throw Error('Input individual mask violates sparse constraints');
    or.push(n);index.set(n.id,{s,o:n});total++;
   }s.orient=or;if(or.length)opts.push(s);
  }
  M.byId[i]=index;M.options[i]=opts;
 }
 if(total!==75301||M.ruleMasks.length!==202)throw Error('Wrong strengthened construction domain');return M;
}
function pairedDescent(M, initial, seed, steps, maxPairs){
  let st=seed>>>0;const random=()=>{st=(Math.imul(st,1103515245)+12345)>>>0;return st/4294967296;};
  let pack=initial.map(r=>M.byId[r.orbit].get(r.signed_id)),current=M.state(pack);
  const trace=[];let considered=0,scores=0,stationary=false;
  const rank=t=>t.c*1000+t.shorts.length;
  function mutual(a,b){return !a.ns.some(r=>b.ns.includes(r)||b.ss.includes(r))&&!a.ss.some(r=>b.ns.includes(r));}
  function joined(t,sa,sb){
    const fresh=[];for(const r of [...sa.ss,...sb.ss])if(!t.sh[r]&&!fresh.includes(r))fresh.push(r);
    let add=0;for(const r of fresh)add+=t.counts[r];
    for(let i=0;i<fresh.length;i++)for(let j=0;j<i;j++){let [a,b]=M.rest(fresh[i],fresh[j]);
      add+=t.sh[a]+t.sh[b];for(let k=0;k<j;k++)if(fresh[k]===a||fresh[k]===b)add++;}
    return (t.c+add)*1000+t.shorts.length+fresh.length;
  }
  function pool(i,t,cut){
    const out=[];for(const s of M.options[i]){
      if(!M.free(s,t.ns,t.sh))continue;const x=M.score(t,s),cost=x[0]*1000+x[1];if(cost>=cut)continue;
      const seen=new Set,or=[];for(const o of s.orient){if(seen.has(o.sig)||!M.ok(o,t.sig))continue;seen.add(o.sig);or.push(o);}
      if(or.length)out.push({s,or,cost});}
    out.sort((a,b)=>a.cost-b.cost);return out;
  }
  for(let step=0;step<steps;step++){
    const act=[];for(let i=0;i<36;i++)for(let j=0;j<i;j++){
      const impact=[...new Set([...pack[i].s.ss,...pack[j].s.ss])].reduce((a,r)=>a+current.counts[r],0);
      act.push({i,j,priority:impact*(.5+random())+random()*2});}
    act.sort((a,b)=>b.priority-a.priority);let proposal=null,cut=rank(current);
    for(const {i,j} of act.slice(0,maxPairs)){
      considered++;const t=M.state(pack.filter((_,k)=>k!==i&&k!==j));
      const left=pool(pack[i].s.i,t,cut),right=pool(pack[j].s.i,t,cut);
      for(const x of left){if(x.cost>=cut)break;for(const y of right){
        if(y.cost>=cut)break;
        if(!mutual(x.s,y.s))continue;
        const val=joined(t,x.s,y.s);scores++;if(val>=cut)continue;
        let os=null;for(const o of x.or){for(const p of y.or)if(M.ok(p,t.sig|o.sig)){os=[o,p];break;}if(os)break;}
        if(!os)continue;
        cut=val;proposal={i,j,x:{s:x.s,o:os[0]},y:{s:y.s,o:os[1]}};
      }}
    }
    if(!proposal){stationary=maxPairs>=630;break;}
    pack[proposal.i]=proposal.x;pack[proposal.j]=proposal.y;current=M.state(pack);
    if(rank(current)!==cut)throw Error('Simultaneous replacement score inconsistency');
    trace.push([step,current.c,current.shorts.length,proposal.x.s.i,proposal.y.s.i]);
  }
  return {sample:323,seed,step_limit:steps,pairs_per_step:maxPairs,support_pairs_considered:considered,complete_pair_scores:scores,
    stationary_under_all_two_support_substitutions:stationary,best:{selected:M.physical(pack),collinear_short_triples:current.c,distinct_short_directions:current.shorts.length},
    improvements:trace,ambient_solution:false};
}
function multiDescent(M,initial,seed,steps,width,limitGroups){
 let rnd=seed>>>0;const rand=()=>{rnd=(Math.imul(rnd,1664525)+1013904223)>>>0;return rnd/4294967296;};
 let pack=initial.map(q=>M.byId[q.orbit].get(q.signed_id)),state=M.state(pack),trace=[],groupsSeen=0,tests=0,optimal=false;
 const target=t=>1000*t.c+t.shorts.length;
 const mutual=(a,b)=>!a.ns.some(r=>b.ns.includes(r)||b.ss.includes(r))&&!a.ss.some(r=>b.ns.includes(r));
 function feasible(i,t,cut){const pool=[];
  for(const s of M.options[pack[i].s.i]){
   if(!M.free(s,t.ns,t.sh))continue;let sc=M.score(t,s),v=sc[0]*1000+sc[1];
   if(v>=cut)continue;
   let seen=new Set,ors=[];for(const o of s.orient){if(!seen.has(o.sig)&&M.ok(o,t.sig)){seen.add(o.sig);ors.push(o);}}
   if(ors.length)pool.push({s,ors,v});
  }return pool.sort((x,y)=>x.v-y.v);
 }
 function augment(t,ss){
  const q=[];for(const s of ss)for(const r of s.ss)if(!t.sh[r]&&!q.includes(r))q.push(r);
  let C=t.c;for(const x of q)C+=t.counts[x];
  for(let i=0;i<q.length;i++)for(let j=0;j<i;j++){
   let [u,v]=M.rest(q[i],q[j]);C+=t.sh[u]+t.sh[v];
   for(let k=0;k<j;k++)if(q[k]===u||q[k]===v)C++;}
  return C*1000+t.shorts.length+q.length;
 }
 for(let step=0;step<steps;step++){
  let act=[];function comb(pos,selected,p){if(selected.length===width){act.push({selected,p:p*(.65+.7*rand())+rand()});return;}
   for(let i=pos;i<=36+selected.length-width;i++){let imp=pack[i].s.ss.reduce((c,r)=>c+state.counts[r],0);comb(i+1,[...selected,i],p+imp);}}
  comb(0,[],0);act.sort((x,y)=>y.p-x.p);let cut=target(state),solution=null;
  for(const group of act.slice(0,limitGroups)){groupsSeen++;const removed=new Set(group.selected),t=M.state(pack.filter((_,i)=>!removed.has(i)));
   const pools=group.selected.map(i=>[i,feasible(i,t,cut)]).sort((u,v)=>u[1].length-v[1].length);
   if(!pools[0][1].length)continue;
   function visit(k,chosen,shapes,sig){
    for(const row of pools[k][1]){
     if(row.v>=cut)break;if(shapes.some(s=>!mutual(s,row.s)))continue;
     const next=[...shapes,row.s],score=augment(t,next);tests++;
     if(score>=cut)continue;
     for(const o of row.ors){if(!M.ok(o,sig))continue;
      const ops=[...chosen,[pools[k][0],{s:row.s,o}]];
      if(k+1===pools.length){cut=score;solution=ops;break;}
      else visit(k+1,ops,next,sig|o.sig);}
    }
   }visit(0,[],[],t.sig);
  }
  if(!solution){optimal=limitGroups>=act.length;break;}
  for(const [i,o]of solution)pack[i]=o;state=M.state(pack);
  if(target(state)!==cut)throw Error('Multi-repair mismatch');
  trace.push([step,state.c,state.shorts.length,solution.map(x=>x[1].s.i)]);
 }
 return {sample:323,seed,width,step_limit:steps,group_limit:limitGroups,group_domains_examined:groupsSeen,
  partial_geometry_scores:tests,exhaustive_neighbourhood_stationary:optimal,best:{selected:M.physical(pack),collinear_short_triples:state.c,distinct_short_directions:state.shorts.length},
  improvements:trace,ambient_solution:false};
}
function restrictSecondSnapshot(M,masks,decode,clauses){
 const offset=M.ruleMasks.reduce((x,y)=>x|y,0n).toString(2).length;
 const atom=new Map,rules=clauses.map(c=>c.required_extra_projective_defects.map(([d,t])=>d*2187+t));
 for(const r of rules)for(const f of r)if(!atom.has(f))atom.set(f,1n<<BigInt(offset+atom.size));
 const newRules=rules.map(r=>r.reduce((m,k)=>m|atom.get(k),0n));M.ruleMasks.push(...newRules);
 let total=0;
 for(const [i,all]of M.geometry.entries()){
  const b=decode(masks[i].bitmaps.live_dormant),opts=[],index=new Map;
  for(const s of all.values()){
   let or=[];for(const o of s.orient){const k=o.id-1;if(!(b[k>>3]&(1<<(k%8))))continue;
    const a=o.sa?M.neg[s.a]:s.a,v=o.sv?M.neg[s.v]:s.v,keys=[...s.one.map(r=>r*2187+a),...s.two.map(r=>r*2187+v),...s.ss.map(r=>r*2187)];
    let sig=0n;for(const f of keys)sig|=atom.get(f)||0n;
    const n={...o,sig:o.sig|sig,checks:[...o.checks,...newRules.filter(m=>(m&sig)!==0n)]};
    if(n.checks.some(m=>(m&n.sig)===m))throw Error('Input individual mask violates sparse constraints');
    or.push(n);index.set(n.id,{s,o:n});total++;
   }s.orient=or;if(or.length)opts.push(s);
  }
  M.byId[i]=index;M.options[i]=opts;
 }
 if(total!==71617||M.ruleMasks.length!==221)throw Error('Wrong strengthened construction domain');return M;
}
const [pos,path,mode,out]=process.argv.slice(2);if(!out||!['check','rebuild'].includes(mode))throw Error('Usage: node repair-470683.mjs POS START.json check|rebuild OUTPUT');
const root=join(pos,'template-bank','joint-independent','global-cap'),input=readInputs(pos),inflate=s=>inflateSync(Buffer.from(s,'base64'));
const M=buildModel(input,inflate);restrictToLatest(M,read(join(root,'native-439344-masks.json')).per_support,inflate,read(join(root,'forced-native-171.json')).clauses);
restrictSecondSnapshot(M,read(join(root,'native-470683-masks.json')).per_support,inflate,[...read(join(root,'native-pencil-58.json')).clauses,{required_extra_projective_defects:[[152,892],[275,0]]}]);
const rows=read(path).best.selected;
let result;if(mode==='rebuild'){
 const fixed=repairCore(M,rows,3232201,150000);if(!fixed.best)throw Error('The preceding screened 29-triple start is required');
 const first=optimize(M,fixed.best.selected,3232247,180),pair=pairedDescent(M,first.best.selected,3232257,15,630),three=multiDescent(M,pair.best.selected,3232267,5,3,7140);
 result={sample:323,best:three.best,initially_unavailable_supports:fixed.unfilled,lost_signed_id:581,unavailable_signed_cell:[325,481],initial_repair_seed:3232201,initial_repair_nodes:fixed.nodes,first_repair:fixed.best.collinear_short_triples,single_stage:first.best.collinear_short_triples,pair_stage:pair.best.collinear_short_triples,three_stage:three.improvements,three_support_neighbourhood_stationary:three.exhaustive_neighbourhood_stationary};
}else result={sample:323,best:{selected:rows}};
result.physical_replay=validatePacking(M,result.best.selected);result.physical_replay.forbidden_cells=470683;result.physical_replay.implied_orbits_dormant=true;result.ambient_solution=false;
writeFileSync(out,JSON.stringify(result)+'\n');console.log(JSON.stringify({shorts:result.physical_replay.distinct_short_directions,collinear:result.physical_replay.all_collinear_short_triples.length}));
