import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync} from 'node:zlib';
import {buildModel} from './cap-repair-latest.mjs';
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
function currentModel(pos){
 const root=join(pos,'template-bank','joint-independent','global-cap'),inflate=s=>inflateSync(Buffer.from(s,'base64')),M=buildModel(readInputs(pos),inflate);
 restrictToLatest(M,read(join(root,'native-439344-masks.json')).per_support,inflate,read(join(root,'forced-native-171.json')).clauses);
 restrictSecondSnapshot(M,read(join(root,'native-470683-masks.json')).per_support,inflate,[...read(join(root,'native-pencil-58.json')).clauses,{required_extra_projective_defects:[[152,892],[275,0]]}]);
 return M;
}


function validatePacking(M, rows) {
  if(!rows.length||new Set(rows.map(r=>r.orbit)).size!==rows.length)throw Error('Need 36 distinct supports');
  const physical=new Int16Array(M.base),maps=[],pack=[];
  for(const r of rows){
    const entry=M.byId[r.orbit].get(r.signed_id);if(!entry)throw Error('Forbidden orientation');
    const {s,o}=entry;if(s.a!==r.a||s.v!==r.v||o.sa!==r.sign_a||o.sv!==r.sign_v)throw Error('ID mismatch');
    const pairs=[...s.one.map(d=>[d,o.sa?M.neg[s.a]:s.a]),...s.two.map(d=>[d,o.sv?M.neg[s.v]:s.v]),...s.ss.map(d=>[d,0])];
    for(const [d,t] of pairs){if(physical[d]>=0&&physical[d]!==t)throw Error('Signed sum conflict');physical[d]=t;}
    maps.push(s);pack.push(entry);
  }
  let meetings=0,disjoint=0;
  for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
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
  return {sample:323,signed_supports:rows.length,rules_satisfied:M.ruleMasks.length,forbidden_cells:470683,
    canonical_projective_directions:[...physical].filter(x=>x>=0).length,
    disjoint_vector_pairs:disjoint,vector_pairs_with_one_shared_short:meetings,
    all_normalized_native_noncollinear_triples:native,all_bose_noncollinear_triples:b[1],
    distinct_short_directions:S.shorts.length,all_collinear_short_triples:triples,cap_satisfied:!triples.length,ambient_solution:false};
}
function boundCap(M,pack,forbidden,thorough=false){
 const t=M.state(pack);if(t.c)throw Error('The forced directions are collinear');const cand=M.pg.filter(r=>!t.ns[r]&&!t.sh[r]&&!forbidden[r]&&!t.counts[r]);
 const links=(x,y)=>!!(t.sh[M.rep[M.plus(x,y)]]||t.sh[M.rep[M.minus(x,y)]]);
 const family=[];const cover=(input)=>{
  const rows=[];for(const x of input){
   let chosen=null;for(const row of rows)if(row.every(y=>links(x,y))&&(!chosen||row.length>chosen.length))chosen=row;
   if(chosen)chosen.push(x);else rows.push([x]);
  }return rows;
 };
 family.push(cover(cand));if(thorough){
  family.push(cover(cand.slice().reverse()));const deg=new Uint16Array(M.V);for(let j=0;j<cand.length;j++)for(let i=0;i<j;i++)if(links(cand[i],cand[j])){deg[cand[i]]++;deg[cand[j]]++;}
  family.push(cover(cand.slice().sort((x,y)=>deg[y]-deg[x]||x-y)));family.push(cover(cand.slice().sort((x,y)=>deg[x]-deg[y]||x-y)));
 }
 const best=family.sort((x,y)=>x.length-y.length)[0];return {fixed_shorts:t.shorts,possible_new_shorts:cand,pairwise_incompatible_classes:best,cap_size_upper_bound:t.shorts.length+best.length};
}
function dsaturBound(M,b,seed,rounds){
 const C=b.possible_new_shorts,S=new Set(b.fixed_shorts),n=C.length;let r=seed>>>0;const R=()=>{r=(Math.imul(1664525,r)+1013904223)>>>0;return r/4294967296;};
 const A=Array.from({length:n},()=>new Uint8Array(n)),degree=new Int16Array(n);
 for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(!M.rest(C[i],C[j]).some(x=>S.has(x))){A[i][j]=A[j][i]=1;degree[i]++;degree[j]++;}
 let best=b.pairwise_incompatible_classes.map(s=>s.slice()),trace=[];
 for(let it=0;it<rounds;it++){
  const color=new Int16Array(n).fill(-1),saturation=new Uint16Array(n),seen=Array.from({length:n},()=>new Uint8Array(n)),counts=new Uint16Array(n),rank=Uint32Array.from({length:n},()=>R()*1e9);
  let largest=0;for(let step=0;step<n;step++){let idx=-1,top=-Infinity;for(let i=0;i<n;i++)if(color[i]<0){
   const z=it%4===0?10000*saturation[i]+degree[i]+rank[i]/1e9:100*saturation[i]+(it%3===0?.5:0)*degree[i]+(it%3===0?5:40)*rank[i]/1e9;
   if(z>top){top=z;idx=i;}
  }let col=-1,quality=-Infinity;for(let j=0;j<largest;j++)if(!seen[idx][j]){const q=it%5===0?-j:counts[j]*1.2+R()*4;if(q>quality){quality=q;col=j;}}
   if(col===-1)col=largest++;color[idx]=col;counts[col]++;for(let i=0;i<n;i++)if(color[i]<0&&A[idx][i]&&!seen[i][col]){seen[i][col]=1;saturation[i]++;}
  }if(largest<best.length){best=Array.from({length:largest},()=>[]);for(let i=0;i<n;i++)best[color[i]].push(C[i]);trace.push([it,largest]);}
 }
 return {sample:323,possible_new_shorts:C,fixed_shorts:b.fixed_shorts,pairwise_incompatible_classes:best,cap_size_upper_bound:b.fixed_shorts.length+best.length,seed,rounds,improvements:trace,ambient_solution:false};
}
function extensibleCore(M,initial,forbidden,bound,seed,rounds){
 let x=seed>>>0;const rand=()=>{x=(Math.imul(x,1664525)+1013904223)>>>0;return x/4294967296;},rows=initial.map(r=>M.byId[r.orbit].get(r.signed_id));
 const fill=new Uint32Array(M.V);for(const options of M.options)for(const s of options){s.third=[];for(let i=0;i<4;i++)for(let j=0;j<i;j++)s.third.push(...M.rest(s.ss[i],s.ss[j]));for(const d of s.ss)fill[d]++;}
 let best=[],score=-1,seen=0,leaves=0;const log=[],archive=[],coarse=(p,t)=>{let n=0;for(const r of M.pg)if(!t.ns[r]&&!forbidden[r]&&!t.counts[r])n++;return n;};
 const eligible=(s,t)=>!s.ss.some(d=>t.counts[d])&&!s.third.some(d=>t.sh[d])&&M.free(s,t.ns,t.sh);
 let wave=-1;function record(p,boundNow){
  const t=M.state(p),k=p.length*10000+boundNow-t.shorts.length/100;
  if(k>score){best=p.slice();score=k;log.push([wave,p.length,t.shorts.length,boundNow]);}
 }
 function step(p,domain){
  let t=M.state(p);const group=new Map,used=new Set(p.map(r=>r.s.i));
  for(const i of Array.from({length:36},(_,j)=>j))if(!used.has(i)){
   const options=domain?domain.filter(r=>r.s.i===i).map(r=>r.s):M.options[i],rv=[];
   for(const s of options){
    if(!eligible(s,t))continue;let live=s.orient.filter(o=>M.ok(o,t.sig));if(!live.length)continue;
    let overlap=0,cover=0;for(const d of s.ss)if(t.sh[d])overlap++;else for(const v of t.shorts){const a=M.rep[M.plus(d,v)],b=M.rep[M.minus(d,v)];if(!t.counts[a]&&!forbidden[a]&&!t.ns[a])cover+=1;if(!t.counts[b]&&!forbidden[b]&&!t.ns[b])cover+=1;}
    rv.push({s,o:live[Math.floor(rand()*live.length)],measure:cover-6*overlap+8*rand()});
   }if(rv.length){rv.sort((a,b)=>a.measure-b.measure);group.set(i,rv);}
  }
  if(!group.size)return null;
  const bins=[...group.values()].sort((a,b)=>a.length-b.length),pool=[];for(const bin of bins){for(const a of bin.slice(0,domain?1:3))pool.push({...a,priority:a.measure+Math.log1p(bin.length)*1.4+rand()*7});}
  pool.sort((a,b)=>a.priority-b.priority);
  let chosen=null,quality=-Infinity;
  for(const a of pool.slice(0,domain?36:48)){
   const next=[...p,a],f=M.state(next);if(coarse(next,f)<112)continue;seen++;const b=bound(M,next,forbidden,true);
   if(b.cap_size_upper_bound<112)continue;const q=b.cap_size_upper_bound-2*f.shorts.length+rand()*9;
   if(q>quality){chosen={h:a,b:b.cap_size_upper_bound};quality=q;}
   if(chosen&&((p.length<14&&seen%3===0)||rand()<.07))break;
  }
  return chosen;
 }
 function grow(p,domain){for(;;){const work=step(p,domain);if(!work)break;p.push(work.h);record(p,work.b);}return p;}
 for(wave=0;wave<rounds;wave++){
  let pack;if(wave===0){pack=grow([],rows);}else if(wave%10===9){pack=[];}else{
   const historic=wave%2===0||!archive.length?best:archive[Math.floor(rand()*archive.length)];pack=historic.slice();
   for(let n=1+Math.floor(rand()*(wave%5===0?9:5));n--&&pack.length;)pack.splice(Math.floor(rand()*pack.length),1);
  }
  grow(pack,null);leaves++;if(pack.length>=best.length-2){archive.push(pack.slice());if(archive.length>22)archive.shift();}
 }
 return {sample:323,seed,rounds,best:{selected:M.physical(best),...bound(M,best,forbidden,true)},qualified_native_supports:best.length,geometric_candidates_bound_tested:seen,completed_descent_leaves:leaves,improvements:log,ambient_solution:false};
}
function growShortCap(M,base,seed,rounds){
 let rnd=seed>>>0;const R=()=>{rnd=(Math.imul(1664525,rnd)+1013904223)>>>0;return rnd/4294967296;};
 const required=base.fixed_shorts,fresh=base.possible_new_shorts,all=[...required,...fresh];let best=[],trace=[],checks=0;
 const lines=Array.from({length:M.V},()=>[]),index=new Set(all);
 for(let j=0;j<all.length;j++)for(let i=0;i<j;i++)for(const k of M.rest(all[i],all[j]))if(index.has(k)&&k!==all[i]&&k!==all[j])lines[k].push([all[i],all[j]]);
 function state(seq){const have=new Uint8Array(M.V),prohibit=new Uint16Array(M.V);for(const d of seq){if(have[d]||prohibit[d])throw Error('Dependent starting cap');for(const r of seq){if(!have[r])continue;for(const x of M.rest(r,d))prohibit[x]++;}have[d]=1;}return {have,prohibit};}
 const shelf=[];for(let i=0;i<rounds;i++){
  const parent=i%13===0?[]:i%3?best:shelf.length?shelf[Math.floor(R()*shelf.length)]:best,added=parent.slice(),kill=1+Math.floor(R()*(i%5?7:14));
  for(let z=0;z<kill&&added.length;z++)added.splice(Math.floor(R()*added.length),1);
  const seq=[...required,...added],{have,prohibit}=state(seq);for(;;){
   let win=Infinity,pick=-1;for(const r of fresh)if(!have[r]&&!prohibit[r]){
    let price=0;const used=new Set;for(const [a,b]of lines[r]){if(have[a]||prohibit[a]||used.has(a))continue;if(have[b]||prohibit[b]){if(have[b]){price++;used.add(a);}continue;}price+=.015;}
    const score=price+R()*(i%8===0?25:5);if(score<win){win=score;pick=r;}checks++;
   }if(pick<0)break;
   for(const v of seq)for(const x of M.rest(v,pick))prohibit[x]++;have[pick]=1;seq.push(pick);added.push(pick);
  }
  if(added.length>best.length){best=added.slice();trace.push([i,required.length+best.length]);}
  if(added.length>=best.length-3){shelf.push(added.slice());if(shelf.length>30)shelf.splice(Math.floor(R()*(shelf.length-1)),1);}
 }
 const cap=[...required,...best].sort((x,y)=>x-y);for(let i=0;i<cap.length;i++)for(let j=0;j<i;j++)if(M.rest(cap[i],cap[j]).some(x=>cap.includes(x)))throw Error('Constructed a collinear triple');
 return {sample:323,seed,rounds,requested_native_short_directions:required,added_tentative_short_directions:best.slice().sort((a,b)=>a-b),explicit_projective_cap:cap,cap_cardinality:cap.length,choices_scored:checks,improvements:trace,ambient_solution:false};
}
function independentDecision(M,base,goal,budget){
 const C=base.possible_new_shorts,S=new Set(base.fixed_shorts),n=C.length,demand=goal-S.size;
 const conflicts=Array.from({length:n},()=>new Uint8Array(n)),globalDegree=new Uint32Array(n);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(M.rest(C[i],C[j]).some(x=>S.has(x))){conflicts[i][j]=conflicts[j][i]=1;globalDegree[i]++;globalDegree[j]++;}
 const ix=Array.from({length:n},(_,i)=>i),order=ix.slice().sort((i,j)=>globalDegree[j]-globalDegree[i]||i-j);let nodes=0,closed=0,maxLevel=0,sol=null;
 // A color class in the compatibility graph is pairwise incompatible.
 function col(verts,reverse){
  const occupied=new Uint8Array(n);for(const i of verts)occupied[i]=1;const result=[];let list=reverse?order:order.slice().reverse();
  for(const i of list)if(occupied[i]){let best=null;for(const group of result)if(group.every(j=>conflicts[i][j])&&(!best||group.length>best.length))best=group;if(!best){best=[];result.push(best);}best.push(i);}
  return result.length;
 }
 function search(verts,k,yes){
  if(++nodes>budget)return null;maxLevel=Math.max(maxLevel,yes.length);if(k<=0){sol=yes.map(i=>C[i]);return null;}
  const bound=Math.min(verts.length,col(verts,false),col(verts,true));if(bound<k){closed++;return 0;}
  let picked=-1,top=-1;for(const i of verts){let count=0;for(const j of verts)count+=conflicts[i][j];if(count>top){top=count;picked=i;}}
  const rest=verts.filter(i=>i!==picked),a=search(rest.filter(i=>!conflicts[i][picked]),k-1,[...yes,picked]);if(a===null)return null;
  const b=search(rest,k,yes);if(b===null)return null;return [C[picked],a,b];
 }
 const proof=search(ix,demand,[]);return {sample:323,fixed_short_count:S.size,possible_new_shorts:n,trial_total_cap_size:goal,decided:proof!==null||sol!==null,proved_upper:proof!==null?goal-1:null,compatible_subset:sol,proof_tree:proof,nodes,closed_leaves:closed,selected_depth:maxLevel,verified_ambient_solution:false};
}
const [pos,start,mode,out]=process.argv.slice(2);
if(!out||!['search','decision','extend','physical'].includes(mode))throw Error('Usage: node cap-first-twenty.mjs POS START.json search|decision|extend|physical OUTPUT');
const M=currentModel(pos),doc=read(start),F=new Uint8Array(M.V);for(const d of [32,39,40,41,52,53,92,108,112,113,123,145,152,159,160,161,254,255,258,280,281,304,305,320,321,322,323,325,326,327,329,343,349,367,376,377,378,390,392,393,402,404,409,425,443,445,447,453,471,472,483,484,485,734,741,742,753,760,765,768,769,770,782,810,811,812,823,824,849,850,851,858,888,889,890,969,970,971,972,973,974,999,1000,1001,1011,1012,1013,1014,1025,1044,1050,1051,1052,1053,1054,1055,1057,1058,1062,1063,1094,1095,1097,1101,1102,1103,1123,1134,1135,1136,1146,1166,1172,1206,1212,1213,1214,1223,1293,1294,1295,1296,1297,1298,1327,1328,1334,1335,1374,1375,1376,1377,1378,1379,1380,1382,1399,1402,1406,1407,1414,1435,1436,1446,1450])F[d]=1;
let result;if(mode==='search'){
 const bound=(m,p,n,th)=>{const b=boundCap(m,p,n,th);if(b.fixed_shorts.length>30&&b.cap_size_upper_bound<=132){
   const t=dsaturBound(m,b,3233451,3);if(t.cap_size_upper_bound<b.cap_size_upper_bound)return t;
 }return b;};
 result=extensibleCore(M,doc.best.selected,F,bound,3233467,18);
}else if(mode==='decision')result=independentDecision(M,doc.best,105,10000);
else if(mode==='extend')result=growShortCap(M,doc.best,3233503,550);
else result=validatePacking(M,doc.best.selected);
writeFileSync(out,JSON.stringify(result)+'\n');
