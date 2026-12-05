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

function capFirst(M,initial,seeds,seed,iterations){
 const n=M.V,fill=new Int32Array(n);let rand=seed>>>0;const R=()=>{rand=(Math.imul(rand,1664525)+1013904223)>>>0;return rand/4294967296;};
 const cost=p=>{const t=M.state(p);if(t.c)throw Error('A cap-first pack violates a line');return p.length*4096-t.shorts.length;};
 const physical=ps=>M.physical(ps),ids=rows=>rows.map(r=>M.byId[r.orbit].get(r.signed_id));
 for(const pool of M.options)for(const s of pool){s.third=[];for(let i=0;i<4;i++)for(let j=0;j<i;j++)s.third.push(...M.rest(s.ss[i],s.ss[j]));for(const d of s.ss)fill[d]++;}
 function capOk(s,t){return !s.ss.some(r=>t.counts[r])&&!s.third.some(r=>t.sh[r])&&M.free(s,t.ns,t.sh);}
 function count(r){let z=0;while(r){r&=r-1n;z++;}return z;}
 const base=ids(initial),baseState=M.state(base),tri=[];for(let j=0;j<baseState.shorts.length;j++)for(let i=0;i<j;i++){const u=baseState.shorts[i],v=baseState.shorts[j];for(const d of M.rest(u,v))if(d>v&&baseState.sh[d])tri.push([u,v,d]);}
 const owners=new Map;for(const d of baseState.shorts){let mask=0n;for(let i=0;i<36;i++)if(base[i].s.ss.includes(d))mask|=1n<<BigInt(i);owners.set(d,mask);}
 let best=seeds.length?ids(seeds):[],bestScore=cost(best),subsets=0;
 const record=[];const retain=p=>{const z=cost(p);if(z<=bestScore)return;best=p.slice();bestScore=z;record.push([iteration,p.length,M.state(p).shorts.length]);};
 let iteration=-1;
 function subset(removed){
  subsets++;if(36-count(removed)<best.length)return;
  const hits=tri.filter(tr=>tr.every(d=>d===1||!!(owners.get(d)&~removed)));if(!hits.length){retain(base.filter((_,j)=>!(removed&(1n<<BigInt(j)))));return;}
  const cut=hits.map(tr=>tr.filter(d=>d!==1).map(d=>owners.get(d)&~removed)).sort((a,b)=>Math.min(...b.map(count))-Math.min(...a.map(count)))[0];
  for(const s of cut.sort((a,b)=>count(a)-count(b)))subset(removed|s);
 }
 if(!seeds.length)subset(0n);
 const archives=[best.slice()];let scanned=0,filled=0;
 function pools(pack,keep){
  const t=M.state(pack),used=new Set(pack.map(h=>h.s.i)),all=[];
  for(let i=0;i<36;i++)if(!used.has(i)){
   const opts=[];for(const s of M.options[i]){
    scanned++;if(!capOk(s,t))continue;const os=s.orient.filter(o=>M.ok(o,t.sig));if(!os.length)continue;
    if(!keep){opts.push(1);continue;}
    let fresh=0,price=0;for(const d of s.ss)if(!t.sh[d]){fresh++;for(const v of t.shorts){const a=M.rep[M.plus(d,v)],b=M.rep[M.minus(d,v)];if(!t.counts[a])price+=fill[a];if(!t.counts[b])price+=fill[b];}}
    opts.push({s,o:os[Math.floor(R()*os.length)],merit:fresh*12+price/(2500+60*t.shorts.length)+R()*6});
   }
   all.push({i,opts});
  }return all;
 }
 function grow(pack,polish){
  for(;;){
   const viable=pools(pack,true).filter(x=>x.opts.length);if(!viable.length)break;
   viable.sort((a,b)=>a.opts.length-b.opts.length);const pivot=viable[Math.floor(R()*Math.min(4,viable.length))];
   pivot.opts.sort((a,b)=>a.merit-b.merit);let ch=pivot.opts[0];
   if(polish&&pack.length>=23&&pivot.opts.length>1){
    let top=-Infinity;for(const h of pivot.opts.slice(0,6)){
     const rem=pools([...pack,h],false),b=rem.reduce((k,row)=>k+(row.opts.length?1000+Math.log1p(row.opts.length):0),0)+R()*3;
     if(b>top){top=b;ch=h;}
    }
   }else if(R()<.26)ch=pivot.opts[Math.floor(R()*Math.min(4,pivot.opts.length))];
   pack.push({s:ch.s,o:ch.o});filled++;
  }
  retain(pack);return pack;
 }
 for(iteration=0;iteration<iterations;iteration++){
  const pick=iteration%11===10?[]:(iteration%4===0?best:archives[Math.floor(R()*archives.length)]),p=pick.slice();
  const kill=iteration%11===10?0:1+Math.floor(R()*(iteration%7===0?12:7));for(let j=0;j<kill&&p.length;j++)p.splice(Math.floor(R()*p.length),1);
  const sol=grow(p,iteration%4!==1);if(sol.length>=best.length-2&&sol!==best){archives.push(sol.slice());if(archives.length>32)archives.splice(1+Math.floor(R()*(archives.length-1)),1);}
 }
 const final=M.state(best),avail=M.pg.filter(r=>!final.ns[r]&&!final.counts[r]);
 return {sample:323,seed,iterations,best:{selected:physical(best),native_supports:best.length,distinct_shorts:final.shorts.length,canonical_shorts:final.shorts,collinear_short_triples:final.c},relaxed_possible_short_directions_including_selected:avail.length,initial_full_cover_subproblems:subsets,geometric_options_scanned:scanned,positive_additions:filled,improvements:record,ambient_solution:false};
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
const [pos,path,mode,out]=process.argv.slice(2);if(!out||!['repair','strengthen','check'].includes(mode))throw Error('Usage: node cap-first-search.mjs POS START.json repair|strengthen|check OUTPUT');
const M=currentModel(pos),start=read(path),ns=new Uint8Array(M.V);const nonshort=[32,39,40,41,52,53,92,108,112,113,123,145,152,159,160,161,254,255,258,280,281,304,305,320,321,322,323,325,326,327,329,343,349,367,376,377,378,390,392,393,402,404,409,425,443,445,447,453,471,472,483,484,485,734,741,742,753,760,765,768,769,770,782,810,811,812,823,824,849,850,851,858,888,889,890,969,970,971,972,973,974,999,1000,1001,1011,1012,1013,1014,1025,1044,1050,1051,1052,1053,1054,1055,1057,1058,1062,1063,1094,1095,1097,1101,1102,1103,1123,1134,1135,1136,1146,1166,1172,1206,1212,1213,1214,1223,1293,1294,1295,1296,1297,1298,1327,1328,1334,1335,1374,1375,1376,1377,1378,1379,1380,1382,1399,1402,1406,1407,1414,1435,1436,1446,1450];
for(const d of nonshort)ns[d]=1;
let result;if(mode==='repair'){
 result=capFirst(M,start.best.selected,[],3233307,55);const pack=result.best.selected.map(r=>M.byId[r.orbit].get(r.signed_id));Object.assign(result,boundCap(M,pack,ns,true));
}else if(mode==='strengthen'){result=extensibleCore(M,start.best.selected,ns,boundCap,3233403,11);
}else {const pack=start.best.selected.map(r=>M.byId[r.orbit].get(r.signed_id));const b=boundCap(M,pack,ns,true);const t=M.state(pack);
 const owners=new Set(pack.map(h=>h.s.i));if(owners.size!==pack.length||t.c||b.fixed_shorts.some(r=>ns[r]))throw Error('Invalid native or short set');
 const Y=b.possible_new_shorts,G=b.pairwise_incompatible_classes.flat().slice().sort((a,b)=>a-b);if(String(Y)!==String(G))throw Error('Invalid partition');
 for(const B of b.pairwise_incompatible_classes)for(let j=0;j<B.length;j++)for(let i=0;i<j;i++)if(!M.rest(B[i],B[j]).some(r=>t.sh[r]))throw Error('Compatible pair in a certificate clique');
 const original=start.cap_size_upper_bound??start.best.cap_size_upper_bound;if(b.cap_size_upper_bound!==original)throw Error('Reported bound does not match input');
 result={verified_native_supports:owners.size,verified_zero_collinear_short_triples:true,extensible_cap_size_at_most:original,ambient_solution:false};
}
writeFileSync(out,JSON.stringify(result)+'\n');console.log(JSON.stringify({native:result.qualified_native_supports??result.best?.native_supports??result.verified_native_supports,bound:result.cap_size_upper_bound??result.best?.cap_size_upper_bound??result.extensible_cap_size_at_most}));
