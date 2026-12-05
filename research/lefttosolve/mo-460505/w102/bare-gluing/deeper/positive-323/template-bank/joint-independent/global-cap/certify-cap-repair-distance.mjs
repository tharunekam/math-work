import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync} from 'node:zlib';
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
function getNeverShort(M,input,inflate,extra){
const no=new Set([...input.root.certified_nonshort,52]);for(const mask of input.masks){const b=inflate(mask.bitmask_zlib_base64);for(const r of M.pg)if(b[(r*2187)>>3]&(1<<((r*2187)%8)))no.add(r);}
for(const r of M.fixedNS)no.add(r);return no;}
function capDistance(M,rows){
 const pack=rows.map(r=>M.byId[r.orbit].get(r.signed_id)),receipt=validatePacking(M,rows);
 const provides=new Map;for(const {s} of pack)for(const r of s.ss)provides.set(r,(provides.get(r)||0n)|(1n<<BigInt(s.i)));
 const atom=receipt.all_collinear_short_triples.map(tri=>tri.filter(r=>r!==1).map(r=>provides.get(r)));
 const pc=x=>{let n=0;while(x){x&=x-1n;n++;}return n;};
 const ids=x=>M.native.map((_,i)=>i).filter(i=>x&(1n<<BigInt(i)));
 let best=37,solutions=new Set(),nodes=0;const seen=new Set;
 function explore(x){if(seen.has(x))return;seen.add(x);nodes++;
  const used=pc(x);if(used>best)return;let pick=null,priority=-1;
  for(const c of atom){if(c.some(e=>(e&x)===e))continue;const inc=[...new Set(c.map(e=>e&~x))];
   const low=Math.min(...inc.map(pc));if(used+low>best)return;
   const rank=100*low+10*(4-inc.length)+inc.map(pc).reduce((a,b)=>a+b,0);
   if(rank>priority){priority=rank;pick=inc;}}
  if(!pick){if(used<best){best=used;solutions=new Set;}if(used===best)solutions.add(x);return;}
  pick.sort((a,b)=>pc(a)-pc(b));for(const e of pick)explore(x|e);
 }
 explore(0n);let maxUpper=0,bestDeleted=null,viable=0,stats={};
 for(const rem of solutions){
  const kept=pack.filter(q=>!(rem&(1n<<BigInt(q.s.i)))),t=M.state(kept);if(t.c!==0)throw Error('Minimum deletion leaves a triple');
  const possible=M.pg.filter(r=>!t.ns[r]&&(t.sh[r]||!t.counts[r]));
  const key=String(possible.length);stats[key]=(stats[key]||0)+1;
  if(possible.length>=112)viable++;
  if(possible.length>maxUpper){maxUpper=possible.length;bestDeleted=ids(rem);}
 }
 return {sample:323,min_geometries_to_replace_for_cap:best,distinct_minimum_repair_sets:solutions.size,
  best_upper_bound_among_minimum_repair_sets:maxUpper,minimum_repair_sets_supporting_112_unfiltered_candidates:viable,
  unfiltered_upper_bound_histogram:stats,one_best_deleted_orbits:bestDeleted,
  minimum_repair_sets:[...solutions].map(ids),distinct_deletion_states:nodes,ambient_completion_proved:false};
}
function auditRemaining(M,rows,never,k,limit=100000){
 const pack=rows.map(r=>M.byId[r.orbit].get(r.signed_id)),receipt=validatePacking(M,rows);
 const provides=new Map;for(const {s}of pack)for(const r of s.ss)provides.set(r,(provides.get(r)||0n)|(1n<<BigInt(s.i)));
 const clauses=receipt.all_collinear_short_triples.map(tri=>tri.filter(d=>d!==1).map(r=>provides.get(r)));
 const pc=x=>{let n=0;while(x){x&=x-1n;n++;}return n;};
 const orbits=x=>M.native.map((_,i)=>i).filter(i=>x&(1n<<BigInt(i)));
 const complete=new Set(),seen=new Set;let truncated=false,rawMax=0,cliqueMax=0,rawPass=0,open=0,witness=null,exactCalls=0,exactNodes=0;
 function check(x){
  if(complete.has(x))return;if(complete.size>=limit){truncated=true;return;}complete.add(x);
  const kept=pack.filter(q=>!(x&(1n<<BigInt(q.s.i)))),t=M.state(kept);
  if(t.c)throw Error('collinear retained points in leaf');
  const opts=M.pg.filter(r=>!t.sh[r]&&!t.ns[r]&&!never.has(r)&&!t.counts[r]);
  const raw=t.shorts.length+opts.length;rawMax=Math.max(rawMax,raw);
  if(raw<112){cliqueMax=Math.max(cliqueMax,raw);return;}
  rawPass++;
  const groups=[];
  for(const a of opts){let target=null;for(const q of groups)if(q.every(b=>M.rest(a,b).some(z=>t.sh[z]))){target=q;break;}
   if(target)target.push(a);else groups.push([a]);}
  let cap=t.shorts.length+groups.length;
  if(cap>=112){const deg=new Map(opts.map(r=>[r,0]));for(let i=0;i<opts.length;i++)for(let j=0;j<i;j++)if(M.rest(opts[i],opts[j]).some(z=>t.sh[z])){deg.set(opts[i],deg.get(opts[i])+1);deg.set(opts[j],deg.get(opts[j])+1);}
   for(const ordered of [opts.slice().reverse(),opts.slice().sort((a,b)=>deg.get(b)-deg.get(a)||a-b),opts.slice().sort((a,b)=>deg.get(a)-deg.get(b)||a-b)]){
    const cls=[];for(const a of ordered){const row=cls.find(q=>q.every(b=>M.rest(a,b).some(z=>t.sh[z])));if(row)row.push(a);else cls.push([a]);}
    cap=Math.min(cap,t.shorts.length+cls.length);if(cap<112)break;}
  }
  if(cap>=112){
   const n=opts.length,adj=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!M.rest(opts[i],opts[j]).some(z=>t.sh[z])){adj[i].push(j);adj[j].push(i);}
   for(let pass=0;pass<12&&cap>=112;pass++){let rnd=998577+pass*1723;
    const rand=()=>{rnd=(Math.imul(rnd,1664525)+1013904223)>>>0;return rnd/4294967296;};
    const used=Array.from({length:n},()=>new Set),cl=new Int16Array(n).fill(-1),tie=opts.map(()=>rand()),deg=adj.map(a=>a.length);let colors=0;
    for(let turn=0;turn<n;turn++){
     let best=-1,score=-1;for(let h=0;h<n;h++)if(cl[h]<0){const u=used[h].size*1e6+(pass%3===2?deg[h]:adj[h].length)*(pass%3===1?0:1000)+tie[h];if(u>score){score=u;best=h;}}
     let c=0;while(used[best].has(c))c++;cl[best]=c;colors=Math.max(colors,c+1);for(const v of adj[best]){used[v].add(c);deg[v]--;}
    }
    for(let i=0;i<n;i++)for(const j of adj[i])if(cl[i]===cl[j])throw Error('Invalid coloring certificate');
    cap=Math.min(cap,t.shorts.length+colors);
   }
  }
  if(cap>=112){
   exactCalls++;const n=opts.length,target=112-t.shorts.length,A=Array.from({length:n},()=>new Uint8Array(n));
   for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!M.rest(opts[i],opts[j]).some(z=>t.sh[z]))A[i][j]=A[j][i]=1;
   let used=0;
   function clique(P,depth){
    if(++used>100000)return null;if(depth>=target)return true;if(P.length+depth<target)return false;
    let rem=P.slice(),verts=[],bound=[],c=0;
    while(rem.length){c++;let color=[],delayed=[];for(const v of rem){if(color.every(u=>!A[u][v])){verts.push(v);bound.push(c);color.push(v);}else delayed.push(v);}rem=delayed;}
    for(let i=verts.length-1;i>=0;i--){if(depth+bound[i]<target)return false;
     const v=verts[i],next=verts.slice(0,i).filter(u=>A[u][v]);let r=clique(next,depth+1);if(r!==false)return r;}
    return false;
   }
   let answer=clique(Array.from({length:n},(_,i)=>i),0);exactNodes+=used;if(answer===false)cap=111;
  }
  cliqueMax=Math.max(cliqueMax,cap);
  if(cap>=112){open++;if(!witness)witness={omitted:orbits(x),raw,clique_bound:cap};}
 }
 function completeSet(x,remaining,i){
  if(truncated)return;if(!remaining){check(x);return;}
  for(let a=i;a<=36-remaining;a++)if(!(x&(1n<<BigInt(a))))completeSet(x|(1n<<BigInt(a)),remaining-1,a+1);
 }
 function rec(x){
  if(truncated||seen.has(x))return;seen.add(x);const n=pc(x);if(n>k)return;let best=null,priority=-1;
  for(const c of clauses){if(c.some(a=>(a&x)===a))continue;const diff=[...new Set(c.map(a=>a&~x))],min=Math.min(...diff.map(pc));
   if(n+min>k)return;let z=min*100+10*(4-diff.length)+diff.map(pc).reduce((a,b)=>a+b,0);
   if(z>priority){best=diff;priority=z;}}
  if(!best){completeSet(x,k-n,0);return;}for(const d of best)rec(x|d);
 }
 rec(0n);return {omitted_support_count:k,all_domains_exhausted:!truncated,repair_branch_states:seen.size,distinct_cap_free_deletion_subsets:complete.size,
 raw_maximum_available_points:rawMax,raw_bound_at_least_112:rawPass,maximum_after_applying_clique_covers_to_raw_survivors:cliqueMax,
 exact_clique_tests:exactCalls,exact_clique_search_branches:exactNodes,upper_bound_at_least_112:open,first_unresolved:witness,ambient_solution:false};
}
const [pos,packingPath,kText,output]=process.argv.slice(2);if(!output)throw Error('Usage: node certify-cap-repair-distance.mjs POS packing.json omitted-count output.json');
const input=readInputs(pos),inflate=s=>inflateSync(Buffer.from(s,'base64')),M=buildModel(input,inflate);
const rows=read(packingPath).best.selected,never=getNeverShort(M,input,inflate);
const k=Number(kText);if(!Number.isInteger(k)||k<0||k>36)throw Error('Invalid omission count');
const ans={minimum_triangle_deletion:capDistance(M,rows),extension_relaxation:auditRemaining(M,rows,never,k,1000000),ambient_solution:false};writeFileSync(output,JSON.stringify(ans)+'\n');console.log(JSON.stringify(ans.extension_relaxation));
