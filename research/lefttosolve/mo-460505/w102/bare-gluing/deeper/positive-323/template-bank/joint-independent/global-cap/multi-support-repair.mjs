import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
import {buildModel,validatePacking} from './cap-repair-latest.mjs';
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
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [pos,path,mode,output,seedTxt,stepsTxt,widthTxt,groupsTxt]=process.argv.slice(2);
 if(!output||!['pair','multi'].includes(mode))throw Error('Usage: node multi-support-repair.mjs POS start.json pair|multi output seed steps width groups');
 const M=buildModel(readInputs(pos),s=>inflateSync(Buffer.from(s,'base64'))),x=read(path).best.selected;
 const n=Number(seedTxt),steps=Number(stepsTxt),lim=Number(groupsTxt);
 const out=mode==='pair'?pairedDescent(M,x,n,steps,lim):multiDescent(M,x,n,steps,Number(widthTxt),lim);
 out.physical_replay=validatePacking(M,out.best.selected);writeFileSync(output,JSON.stringify(out)+'\n');}
