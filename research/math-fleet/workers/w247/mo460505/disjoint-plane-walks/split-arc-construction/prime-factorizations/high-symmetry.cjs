const {id,compose,inverse,isoms,factorTables}=require('./factorizations.cjs');
function vertexTypes(F){
 const stats=Array.from({length:14},()=>[0,0,0,0,0,0,0,0]);
 for(let a=0;a<13;a++)for(let b=0;b<a;b++){
  const seen=new Set();
  for(let s=0;s<14;s++)if(!seen.has(s)){
   let x=s,cc=a,cycle=[];while(!seen.has(x)){seen.add(x);cycle.push(x);x=F.partner[x][cc];cc=cc===a?b:a;}
   for(const v of cycle)stats[v][cycle.length/2]++;
  }
 }
 return stats.map(row=>row.join(','));
}
function matchedTriples(){
 const ranges=n=>Array.from({length:n},(_,i)=>i),g=x=>x===13?13:3*x%13;
 const encode=(a,b)=>14*Math.min(a,b)+Math.max(a,b),decode=e=>[Math.floor(e/14),e%14];
 const move=e=>encode(...decode(e).map(g));
 const fixed=Array.from(new Set([encode(0,13),...ranges(12).map(j=>encode(j+1,12-j))])).sort((a,b)=>a-b);
 const orbit=new Map();let n=0;
 for(let i=0;i<14;i++)for(let j=i+1;j<14;j++){let e=encode(i,j);if(fixed.includes(e)||orbit.has(e))continue;
  for(let h=0;h<3;h++){orbit.set(e,n);e=move(e);}n++;}
 if(n!==28)throw Error('edge orbits');
 const list=[];
 function cmp(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
 function solve(left,mask,path){
  if(!left){const m=[...path].sort((a,b)=>a-b),t=m.map(move).sort((a,b)=>a-b),u=t.map(move).sort((a,b)=>a-b);
   if(cmp(m,t)<0&&cmp(m,u)<0)list.push([mask,m]);return;}
  const bit=left&-left,x=31-Math.clz32(bit);left^=bit;
  for(let v=left;v;v&=v-1){const b=v&-v,y=31-Math.clz32(b),e=encode(x,y),o=orbit.get(e);
   if(o===undefined||mask>>o&1)continue;path.push(e);solve(left^b,mask|(1<<o),path);path.pop();}
 }
 solve(16383,0,[]);list.sort(([u,a],[v,b])=>u-v||cmp(a,b));
 if(list.length!==17280)throw Error('moving matching count');
 return {list,decode,move,fixed};
}
function effectiveNormalizer() {
 const n=14,id=Array.from({length:n},(_,i)=>i),g=id.map(x=>x===13?13:3*x%13),
  cycles=[],seen=new Set([0,13]),edge=(a,b)=>14*Math.min(a,b)+Math.max(a,b);
 for(let x=1;x<13;x++)if(!seen.has(x)){const row=[x,g[x],g[g[x]]];for(const v of row)seen.add(v);cycles.push(row);}
 const perm=a=>a.length?a.flatMap(x=>perm(a.filter(y=>y!==x)).map(b=>[x,...b])):[[]];
 const fixed=new Set([edge(0,13),...id.slice(1,13).map(x=>edge(x,13-x))]);
 const elems=[];for(const power of [1,2])for(let swap=0;swap<2;swap++)for(const dst of perm([0,1,2,3]))for(let ph=0;ph<81;ph++){
  let h=Array(14),z=ph;h[0]=swap?13:0;h[13]=swap?0:13;
  for(let i=0;i<4;i++){for(let j=0;j<3;j++)h[cycles[i][j]]=cycles[dst[i]][(power*j+z%3)%3];z=Math.floor(z/3);}
  if(![...fixed].every(e=>fixed.has(edge(h[Math.floor(e/14)],h[e%14]))))continue;
  const a=h.map(v=>g[v]),b=a.map(v=>g[v]);let ok=true;
  for(const q of [a,b]){let i=0;while(i<14&&h[i]===q[i])i++;if(h[i]>q[i])ok=false;}
  if(ok)elems.push(h);
 }
 if(elems.length!==96)throw Error('normalizer size');
 const canonical=new Map();for(const [j,p]of elems.entries()){canonical.set(p.join(),j);canonical.set(p.map(x=>g[x]).join(),j);canonical.set(p.map(x=>g[g[x]]).join(),j);}
 const mult=elems.map(p=>elems.map(q=>canonical.get(q.map(x=>p[x]).join())));
 const e=canonical.get(id.join()),inv=elems.map((_,i)=>mult[i].indexOf(e));
 const subs=new Map();for(let a=0;a<96;a++)for(let b=0;b<=a;b++){
  const s=new Set([e]);for(const x of s){s.add(mult[a][x]);s.add(mult[b][x]);if(s.size>4)break;}
  if(s.size===4)subs.set([...s].sort((x,y)=>x-y).join(),[...s].sort((x,y)=>x-y));
 }
 const done=new Set(),reps=[];for(const [key,sub]of subs){
  if(done.has(key))continue;const orb=new Set();for(let h=0;h<96;h++)orb.add(sub.map(x=>mult[h][mult[x][inv[h]]]).sort((a,b)=>a-b).join());
  for(const k of orb)done.add(k);
  const cyclic=sub.some(x=>mult[x][x]!==e);reps.push({members:sub,conjugates:orb.size,type:cyclic?'C4':'V4'});
 }
 return {elems,mult,reps,total:subs.size,identity:e,g};
}
function fourSubgroupCovers(collect=true) {
 const {list,decode,move,fixed}=matchedTriples(),N=effectiveNormalizer(),owner=new Map();
 for(const [i,[mask,row]] of list.entries()){let s=row;for(let j=0;j<3;j++){owner.set(s.join(),i);s=s.map(move).sort((a,b)=>a-b);}}
 const acts=new Map(),ep=(x,y)=>14*Math.min(x,y)+Math.max(x,y);
 const needed=new Set(N.reps.flatMap(s=>s.members));for(const h of needed){
  const p=N.elems[h];const mapping=new Uint16Array(list.length);
  for(let i=0;i<list.length;i++){const r=list[i][1].map(e=>ep(p[Math.floor(e/14)],p[e%14])).sort((a,b)=>a-b),j=owner.get(r.join());if(j===undefined)throw Error('action');mapping[i]=j;}
  acts.set(h,mapping);
 }
 const results=[],allCovers=new Map();
 for(const sub of N.reps){
  const seen=new Uint8Array(list.length),byEdge=Array.from({length:28},()=>[]),opts=[];
  for(let i=0;i<list.length;i++)if(!seen[i]){
   const O=[...new Set(sub.members.map(h=>acts.get(h)[i]))];for(const j of O)seen[j]=1;
   let mask=0,disj=true;for(const j of O){if(mask&list[j][0])disj=false;mask|=list[j][0];}
   if(!disj)continue;const n=opts.length;opts.push({mask,O});for(let b=0;b<28;b++)if(mask>>b&1)byEdge[b].push(n);
  }
  let total=0;const sel=[];function search(mask){if(!mask){total++;
    if(collect){let chosen=sel.flatMap(i=>opts[i].O).sort((a,b)=>a-b);if(chosen.length!==4)throw Error('orbit lengths');allCovers.set(chosen.join(),chosen);}return;}
   const j=31-Math.clz32(mask&-mask);for(const i of byEdge[j])if((mask&opts[i].mask)===opts[i].mask){sel.push(i);search(mask^opts[i].mask);sel.pop();}
  }
  search((1<<28)-1);results.push({...sub,eligible:opts.length,total});
 }
 return {results,allCovers,list,decode,move,fixed};
}
function classifyQuartets(components,normalizer) {
 const {list,decode,move,fixed,allCovers}=components,owner=new Map(),ep=(x,y)=>14*Math.min(x,y)+Math.max(x,y);
 for(const [i,[mask,row]] of list.entries()){let s=row;for(let j=0;j<3;j++){owner.set(s.join(),i);s=s.map(move).sort((a,b)=>a-b);}}
 const cache=new Map();
 function image(i,p){const m=list[i][1].map(e=>ep(p[Math.floor(e/14)],p[e%14])).sort((a,b)=>a-b);return owner.get(m.join());}
 const canonical=new Map();
 for(const indices of allCovers.values()){
  const orbit=normalizer.elems.map((p,h)=>indices.map(i=>{const key=i*96+h;if(!cache.has(key))cache.set(key,image(i,p));return cache.get(key);}).sort((a,b)=>a-b));
  orbit.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]||a[3]-b[3]);canonical.set(orbit[0].join(),orbit[0]);
 }
 const rows=[];for(const indices of canonical.values()){
  const factors=[fixed.map(decode)];for(const i of indices){let m=list[i][1];for(let k=0;k<3;k++){factors.push(m.map(decode));m=m.map(move).sort((a,b)=>a-b);}}
  const F=factorTables(factors),aut=isoms(F,F,false,vertexTypes(F)),order=aut.length;
  const actions=aut.filter(p=>p.join()!==id.join()&&compose(p,compose(p,p)).join()===id.join());
  if(actions.some(p=>p.filter((v,i)=>v===i).length!==2))throw Error('fixed-vertex count');
  const marked=normalizer.g,conj=new Set();for(const h of aut){const ih=inverse(h);for(const t of [marked,compose(marked,marked)])conj.add(compose(compose(h,t),ih).join());}
  if(conj.size!==actions.length)throw Error('another order-three conjugacy class');
  rows.push({indices,order,subgroups:conj.size/2,generator:marked,factors});
 }
 return rows;
}

const fs=require('node:fs'),path=require('node:path');
const n=effectiveNormalizer(),raw=fourSubgroupCovers(),models=classifyQuartets(raw,n);
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),'utf8'));
const all=[];for(const [i,m] of models.entries())if(m.order===12)all.push({family:'quartet-normalizer',member:i,order:m.order,generator:m.generator,factors:m.factors});
for(const [family,rest] of [['tetrahedral',read('tetrahedral.json').models],['seven',read('../order-seven-factorizations/classes.json')],['thirteen',read('thirteen.json')]])for(const [i,m] of rest.entries())if(m.classes.length)all.push({family,member:i,order:m.order,generator:m.classes[0].generator,factors:m.factors});
const expected=read('high-symmetry.json');
if(JSON.stringify(all)!==JSON.stringify(expected)||all.length!==89)throw Error('catalogue reconstruction');
console.log(JSON.stringify({quartets:n.total,quartet_orbits:n.reps.length,cover_rows:raw.results,normalized_covers:raw.allCovers.size,quartet_classes:models.map(m=>({indices:m.indices,order:m.order,subgroups:m.subgroups})),total:all.length}));
