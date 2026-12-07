import {population32} from '../../frontier.mjs';
export function localPhysical(tree){
 const {low,high,level}=tree,N=low.length,root=N-1,U0=new Uint32Array(N),U1=U0.slice();const test=(l,h,id,i)=>i<32?(l[id]>>>i)&1:(h[id]>>>(i-32))&1;
 for(let id=2;id<N;id++){const a=low[id],b=high[id],i=level[id];U0[id]=U0[a]|U0[b];U1[id]=U1[a]|U1[b];if(i<32)U0[id]|=1<<i;else U1[id]|=1<<(i-32);}
 const P0=U0.slice(),P1=U1.slice(),T0=U0.slice(),T1=U1.slice(),rows=[];
 for(let d=1;d<=14;d++){let pairs=0,triples=0,tests=0;
  for(let i=2;i<N;i++){const a=low[i],b=high[i],p=level[i],s=p-d,t=p-2*d,q=p-3*d;let p0=P0[a]|P0[b],p1=P1[a]|P1[b],t0=T0[a]|T0[b],t1=T1[a]|T1[b];
   if(s>=0&&test(U0,U1,b,s)){if(s<32)p0|=1<<s;else p1|=1<<(s-32);pairs++;}
   if(t>=0&&test(P0,P1,b,t)){if(t<32)t0|=1<<t;else t1|=1<<(t-32);triples++;}
   if(q>=0){tests++;if(test(T0,T1,b,q))throw Error('four-term progression '+[i,q,d]);}
   P0[i]=p0;P1[i]=p1;T0[i]=t0;T1[i]=t1;}
  rows.push({d,pair_insertions:pairs,triple_insertions:triples,quad_tests:tests,root_pair_starts:P0[root]+P1[root]*2**32,root_triple_starts:T0[root]+T1[root]*2**32});}
 return {nodes:N-2,passes:14,node_iterations:(N-2)*14,all_4aps:0,rows};
}
export function physicalRange(lo,hi,upper,tree){
 const full=(1<<23)-1,early=[],at=Array.from({length:23},()=>[]);
 for(let d=1;d<=14;d++)for(let a=0;a+3*d<45;a++){const y=a+3*d;if(y<22)continue;const f=1<<(y-22);let near=0,far=0;
  for(const p of [a,a+d,a+2*d])if(p<22)near|=1<<p;else far|=1<<(p-22);if(!far)early.push([near,f]);else at[a+2*d-22].push([near,far,f]);}
 let near=0,low=0,internallyBlocked=0,pruned=0,nodes=0,words=0,fingerprint=0,first=0,last=0;
 for(let c=lo;c<hi;c++){const k=population32(c);if(k<7){low++;continue;}let bad=false;for(let d=1;d<=7;d++)if(c&(c>>>d)&(c>>>(2*d))&(c>>>(3*d))){bad=true;break;}if(bad){internallyBlocked++;continue;}
  near++;const need=21-k;let holes=0;for(const [p,b] of early)if((p&c)===p)holes|=b;
  if(upper[full^holes]<need){pruned++;continue;}const active=at.map(rs=>rs.filter(r=>(r[0]&c)===r[0]));
  function walk(live,on,rem){nodes++;if(!rem){const w=c+on*2**22;if(!tree.accepts(w))throw Error('missing physical word '+w);
   if(!words)first=w;last=w;words++;fingerprint=(fingerprint+w%4294967291)%4294967291;return;}
   if(upper[live]<rem)return;const b=live&-live,i=31-Math.clz32(b),rest=live^b,held=on|b;let yes=rest;
   for(const row of active[i])if((row[1]&held)===row[1])yes&=~row[2];walk(rest,on,rem);walk(yes,held,rem-1);}
  walk(full^holes,0,need);}
 return {lo,hi,near,below_seven:low,intrinsically_blocked:internallyBlocked,root_pruned:pruned,nodes,words,fingerprint_mod4294967291:fingerprint,first,last};
}
export function residualSession(tree,upper,limit=600000){
 const full=(1<<23)-1,by=Array.from({length:23},()=>new Map());for(let u=2;u<tree.low.length&&tree.level[u]<23;u++)by[tree.level[u]].set(tree.low[u]*67108864+tree.high[u],u);
 const crossing=[],intrinsic=Array.from({length:23},()=>[]);for(let d=1;d<=14;d++)for(let a=0;a+3*d<45;a++){let c=0,f=0;for(let i=0;i<4;i++){const j=a+i*d;if(j<22)c|=1<<j;else f|=1<<(j-22);}if(c&&f)crossing.push([c,f]);if(!c)intrinsic[a-22].push(f^(1<<(a-22)));}
 const memo=new Map(),stats={probes:0,pruned:0,hits:0,states:0,flush:0,terminal:0};
 function rec(live,rem,edges){stats.probes++;if(!rem){stats.terminal++;return 1;}if(upper[live]<rem){stats.pruned++;return 0;}
  const sorted=[...new Set(edges.filter(e=>(live&e)===e&&population32(e)<=rem))].sort((a,b)=>a-b),all=new Set(sorted);
  const short=sorted.filter(e=>{if(population32(e)<3)return true;const f=e&-e,l=1<<(31-Math.clz32(e));return !all.has(e^f)&&!all.has(e^l)&&!all.has(f|l);});
  let key=String.fromCharCode(live&65535,live>>>16,rem);for(const e of short)key+=String.fromCharCode(e&65535,e>>>16);
  const cached=memo.get(key);if(cached!==undefined){stats.hits++;return cached;}
  const bit=live&-live,j=31-Math.clz32(bit),rest=live^bit,no=short.filter(e=>!(e&bit)),lo=rec(rest,rem,no),yes=no.slice();let ban=0;
  for(const e of short){if(!(e&bit))continue;const r=e^bit;if(!(r&(r-1)))ban|=r;else yes.push(r);}
  for(const e of intrinsic[j])if((rest&e)===e)yes.push(e);const hi=rec(rest&~ban,rem-1,yes);
  let id=lo;if(hi){id=by[22-j].get(lo*67108864+hi);if(id===undefined)throw Error('unrepresented residual family');}
  if(memo.size>=limit){memo.clear();stats.flush++;}memo.set(key,id);stats.states++;return id;
 }
 function expected(c){let id=tree.low.length-1;while(id>1&&tree.level[id]>=23){const p=44-tree.level[id],bit=1<<p;if(c&(bit-1))return 0;
  if(c&bit){c^=bit;id=tree.high[id];}else id=tree.low[id];}return c?0:id;}
 function range(lo,hi){let near=0,positive=0,physical=0;const before={...stats};
  for(let c=lo;c<hi;c++){const k=population32(c);if(k<7)continue;let bad=false;for(let d=1;d<=7;d++)if(c&(c>>>d)&(c>>>(2*d))&(c>>>(3*d))){bad=true;break;}if(bad)continue;
   near++;let ban=0;const edges=[];for(const [n,f] of crossing)if((n&c)===n){if(!(f&(f-1)))ban|=f;else edges.push(f);}
   const got=rec(full&~ban,21-k,edges);if(got!==expected(c))throw Error('incorrect constructed root: '+c);if(got){positive++;physical+=tree.counts[got];}}
  return {lo,hi,near,positive,physical,work:Object.fromEntries(Object.keys(stats).map(k=>[k,stats[k]-before[k]]))};}
 return {range,stats};
}