'use strict';
const fs=require('node:fs'),path=require('node:path'),z=require('node:zlib'),crypto=require('node:crypto');
function profile(word,rows){
 const n=rows.length,arc=(i,j)=> !!(rows[i]>>j&1),blank=(i,j)=> i===j||!(arc(i,j)||arc(j,i));let cid=Array(n).fill(-1),parts=[];
 for(let a=0;a<n;a++)if(cid[a]<0){let cc=[a];cid[a]=parts.length;for(let p=0;p<cc.length;p++)for(let b=0;b<n;b++)if(cid[b]<0&&blank(cc[p],b)){cid[b]=cid[a];cc.push(b);}parts.push(cc);}
 const multipartite=cid.every((c,i)=>cid.every((d,j)=>(c===d)===blank(i,j)));
 let acyclicPairs=multipartite;
 if(multipartite)for(let x=0;x<parts.length;x++)for(let y=x+1;y<parts.length;y++){
  const left=parts[x],right=parts[y];for(const i of left)for(const j of left)if(right.some(k=>arc(i,k)&&!arc(j,k))&&right.some(k=>arc(j,k)&&!arc(i,k)))acyclicPairs=false;
 }
 let cyclic=0,partsMatch=true,allowed=0;
 for(let i=0,q=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++,q++){
  const t=word[q]==='1',cycle=arc(i,j)&&arc(j,k)&&arc(k,i)||arc(j,i)&&arc(i,k)&&arc(k,j);
  if(t&&cycle)cyclic++;
  const noFork=!(arc(i,j)&&arc(i,k)||arc(j,i)&&arc(j,k)||arc(k,i)&&arc(k,j));
  const noIsolated=!(blank(i,j)&&blank(i,k)||blank(j,i)&&blank(j,k)||blank(k,i)&&blank(k,j));
  if(noFork&&noIsolated)allowed++;
  if(t!==!!(noFork&&noIsolated))partsMatch=false;
 }
 return {cyclic_tripartites:cyclic,multipartite,bipartite_acyclic:acyclicPairs,parts:parts.map(x=>x.length).sort((a,b)=>a-b),full_FDF_complement:partsMatch,candidate_ordinary:allowed};
}
function allTripartite(word,save){
 const n=13,all=(1<<n)-1,edges=Array.from({length:n},()=>Array.from({length:n},()=>new Uint8Array(n)));
 for(let a=0,k=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,k++)if(word[k]==='1'){
  edges[a][b][c]=edges[a][c][b]=edges[b][a][c]=edges[b][c][a]=edges[c][a][b]=edges[c][b][a]=1;
 }
 const parts=[[],[]],vertices=new Map();
 function independent(start,sel,mask) {
  if(sel.length>=4){parts[sel.length-4].push(mask);vertices.set(mask,sel.slice());}
  if(sel.length===5)return;
  for(let v=start;v<n;v++){if(sel.some((i,p)=>sel.slice(p+1).some(j=>edges[i][j][v])))continue;
   sel.push(v);independent(v+1,sel,mask|(1<<v));sel.pop();}
 }
 independent(0,[],0);
 const memo=new Map();
 function pairings(P,Q){
  let key=P+','+Q;if(memo.has(key))return memo.get(key);
  const X=vertices.get(P),Y=vertices.get(Q);
  function rowChoices(v,other){const res=[];
   for(let r=0;r<(1<<other.length);r++){let ok=true;
    for(let j=0;ok&&j<other.length;j++)for(let k=j+1;ok&&k<other.length;k++)
     if(!!edges[v][other[j]][other[k]] === !!((r>>j&1)&&(r>>k&1)))ok=false;
    if(ok)res.push(r);
   }return res;
  }
  const opts=X.map(i=>rowChoices(i,Y)),rev=Y.map(j=>rowChoices(j,X));
  const local=[],result=[],reverse=new Uint8Array(Y.length);
  function rec(k,encoded){
   if(k===X.length){result.push({encoded,rows:local.slice()});return;}
   const prefix=(1<<(k+1))-1;
   for(const r of opts[k]){
    if(local.some(z=> (z&~r)!==0&&(r&~z)!==0))continue;
    let ok=true;
    for(let j=0;j<Y.length;j++){reverse[j]=(reverse[j]&((1<<k)-1))|((1-(r>>j&1))<<k);
     if(!rev[j].some(z=>(z&prefix)===reverse[j]))ok=false;}
    if(ok){local.push(r);rec(k+1,encoded|(r<<(k*Y.length)));local.pop();}
   }
  }
  rec(0,0);memo.set(key,result);return result;
 }
 let partitions=0,admissiblePartitions=0,best=[],total=0;
 for(const C of parts[1])for(const A of parts[0]) {
  if(C&A)continue;
  const B=all^(C|A);
  if(A>=B||!vertices.has(B))continue;
  partitions++;const X=vertices.get(A),Y=vertices.get(B),Z=vertices.get(C);
  const xy=pairings(A,B),xz=pairings(A,C),yz=pairings(B,C);
  if(!xy.length||!xz.length||!yz.length)continue;
  let solutions=0;
  for(const p of xy)for(const q of xz){
   let specified=0,required=0,ok=true;
   for(let j=0;j<Y.length&&ok;j++)for(let k=0;k<Z.length&&ok;k++)for(let i=0;i<X.length&&ok;i++){
    const a=p.rows[i]>>j&1,b=q.rows[i]>>k&1,present=edges[X[i]][Y[j]][Z[k]];
    if(a===b){if(present)ok=false;continue;}
    const bit=1<<(j*Z.length+k),orientation=present?a:1-a;
    if(specified&bit){if(!!(required&bit)!==!!orientation)ok=false;}
    else {specified|=bit;if(orientation)required|=bit;}
   }
   if(!ok)continue;
   for(const r of yz)if((r.encoded&specified)===required){
     solutions++;const out=new Uint16Array(n);
     for(const [S,T,h]of[[X,Y,p],[X,Z,q],[Y,Z,r]])
       for(let u=0;u<S.length;u++)for(let v=0;v<T.length;v++)
         if(h.rows[u]>>v&1)out[S[u]]|=1<<T[v];else out[T[v]]|=1<<S[u];
     if(save)save(Array.from(out));
     if(!best.length)best=Array.from(out);
   }
  }
  if(solutions)admissiblePartitions++;total+=solutions;
 }
 return {independent_four:parts[0].length,independent_five:parts[1].length,partitions,admissiblePartitions,total,best};
}
function enumerateSizes(word,sizes,save){
 const n=13,all=(1<<n)-1,edges=Array.from({length:n},()=>Array.from({length:n},()=>new Uint8Array(n)));
 for(let a=0,k=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,k++)if(word[k]==='1'){
  edges[a][b][c]=edges[a][c][b]=edges[b][a][c]=edges[b][c][a]=edges[c][a][b]=edges[c][b][a]=1;
 }
 const memo=new Map();
 function pairings(P,Q){
  let key=P+','+Q;if(memo.has(key))return memo.get(key);
  const X=vertices.get(P),Y=vertices.get(Q);
  function rowChoices(v,other){const res=[];
   for(let r=0;r<(1<<other.length);r++){let ok=true;
    for(let j=0;ok&&j<other.length;j++)for(let k=j+1;ok&&k<other.length;k++)
     if(!!edges[v][other[j]][other[k]] === !!((r>>j&1)&&(r>>k&1)))ok=false;
    if(ok)res.push(r);
   }return res;
  }
  const opts=X.map(i=>rowChoices(i,Y)),rev=Y.map(j=>rowChoices(j,X));
  const local=[],result=[],reverse=new Uint8Array(Y.length);
  function rec(k,encoded){
   if(k===X.length){result.push({encoded,rows:local.slice()});return;}
   const prefix=(1<<(k+1))-1;
   for(const r of opts[k]){
    if(local.some(z=> (z&~r)!==0&&(r&~z)!==0))continue;
    let ok=true;
    for(let j=0;j<Y.length;j++){reverse[j]=(reverse[j]&((1<<k)-1))|((1-(r>>j&1))<<k);
     if(!rev[j].some(z=>(z&prefix)===reverse[j]))ok=false;}
    if(ok){local.push(r);rec(k+1,encoded|(r<<(k*Y.length)));local.pop();}
   }
  }
  rec(0,0);memo.set(key,result);return result;
 }
 let partitions=0,admissiblePartitions=0,total=0,best=[];
 const need=new Set(sizes),vertices=new Map(),bySize=Array.from({length:n+1},()=>[]),taken=[];
 function independent(start,sel,mask) {
  if(need.has(sel.length)){bySize[sel.length].push(mask);vertices.set(mask,sel.slice());}
  if(sel.length===Math.max(...sizes))return;
  for(let v=start;v<n;v++){if(sel.some((i,p)=>sel.slice(p+1).some(j=>edges[i][j][v])))continue;
   sel.push(v);independent(v+1,sel,mask|(1<<v));sel.pop();}
 }
 independent(0,[],0);
 function inspect() {
  partitions++;let maps=[];
  for(let b=1;b<taken.length;b++)for(let a=0;a<b;a++) {
   const options=pairings(taken[a],taken[b]);
   if(!options.length)return;
   maps.push({a,b,p:vertices.get(taken[a]),q:vertices.get(taken[b]),options});
  }
  maps.sort((x,y)=>x.options.length-y.options.length);
  const out=new Uint16Array(n),adj=new Uint16Array(n);let sols=0;
  function dfs(l) {
   if(l===maps.length){if(save)save(Array.from(out),sizes);if(!best.length)best=Array.from(out);sols++;return;}
   const {p,q,options}=maps[l];
   for(const h of options){let ok=true;
    outer: for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++){
     const a=p[i],b=q[j],arc=h.rows[i]>>j&1;
     for(let u=adj[a]&adj[b];u;u&=u-1){
      const c=31-Math.clz32(u&-u),cycle=arc?(out[b]>>c&1)&&(out[c]>>a&1):(out[a]>>c&1)&&(out[c]>>b&1);
      if(cycle!==edges[a][b][c]){ok=false;break outer;}
     }
    }
    if(!ok)continue;
    for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++){const a=p[i],b=q[j];
     adj[a]|=1<<b;adj[b]|=1<<a;if(h.rows[i]>>j&1)out[a]|=1<<b;else out[b]|=1<<a;}
    dfs(l+1);
    for(let a of p)for(let b of q){adj[a]&=~(1<<b);adj[b]&=~(1<<a);out[a]&=~(1<<b);out[b]&=~(1<<a);}
   }
  }
  dfs(0);total+=sols;if(sols)admissiblePartitions++;
 }
 function choose(idx,used){
  if(idx===sizes.length){if(used!==all)throw Error('bad partition');inspect();return;}
  const remain=all^used,opts=idx===sizes.length-1?(vertices.has(remain)?[remain]:[]):bySize[sizes[idx]];
  for(const P of opts){if(P&used||(idx&&sizes[idx]===sizes[idx-1]&&P<=taken[idx-1]))continue;
   taken.push(P);choose(idx+1,used|P);taken.pop();}
 }
 choose(0,0);return {partitions,admissiblePartitions,total,best};
}
function canonicalFDF(out){
 const n=out.length,has=(i,j)=>out[i]>>j&1,seen=new Set(),parts=[];
 for(let i=0;i<n;i++)if(!seen.has(i)){const p=[];for(let j=0;j<n;j++)if(!has(i,j)&&!has(j,i)){p.push(j);seen.add(j);}parts.push(p);}
 parts.sort((a,b)=>a.length-b.length);
 let best=null,partAut=0,twinAut=1,distinct=0;
 const perm=[],used=new Set();
 function dfs(){
  if(perm.length<parts.length){const sz=parts[perm.length].length;for(let j=0;j<parts.length;j++)
   if(!used.has(j)&&parts[j].length===sz){used.add(j);perm.push(j);dfs();perm.pop();used.delete(j);}return;}
  const order=[],freq=[];
  for(const l of perm){
   const rows=parts[l].map(i=>[perm.map(q=>parts[q].reduce((z,j)=>z+has(i,j),0)),i]);
   rows.sort((a,b)=>{for(let k=0;k<perm.length;k++)if(a[0][k]!==b[0][k])return a[0][k]-b[0][k];return a[1]-b[1];});
   for(let i=0;i<rows.length;){let j=i+1;while(j<rows.length&&String(rows[j][0])===String(rows[i][0])){
     if(out[rows[i][1]]!==out[rows[j][1]]||out.some(mask=>(mask>>rows[i][1]&1)!==(mask>>rows[j][1]&1)))throw Error('degree class not twins');
     j++;}freq.push(j-i);i=j;}
   for(const r of rows)order.push(r[1]);
  }
  const rows=order.map(a=>order.reduce((z,b,i)=>z|(has(a,b)<<i),0)),key=rows.map(m=>m.toString(16).padStart(4,'0')).join('');
  if(best===null||key<best){best=key;partAut=1;twinAut=1;distinct=freq.length;for(const f of freq)for(let i=2;i<=f;i++)twinAut*=i;}
  else if(key===best)partAut++;
 }
 dfs();return {key:best,automorphisms:partAut*twinAut,distinct_rows:distinct};
}
function ordinaryAut(word) {
 const n=13,e=Array.from({length:n},()=>Array.from({length:n},()=>new Uint8Array(n))),deg=new Uint16Array(n),co=Array.from({length:n},()=>new Uint8Array(n));
 for(let a=0,t=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,t++)if(word[t]==='1'){
  deg[a]++;deg[b]++;deg[c]++;for(const [x,y,z]of[[a,b,c],[a,c,b],[b,c,a],[b,a,c],[c,a,b],[c,b,a]]){co[x][y]++;e[x][y][z]=1;}
 }
 let color=Array.from(deg),unique=new Set(color).size;
 for(;;){const sig=color.map((c,i)=>[c,...color.map((d,j)=>d*16+co[i][j]).sort((a,b)=>a-b)].join(',')),keys=[...new Set(sig)].sort();color=sig.map(s=>keys.indexOf(s));if(keys.length===unique)break;unique=keys.length;}
 const inv=Array.from({length:n},(_,i)=>color.reduce((q,c,j)=>q|(Number(c===color[i])<<j),0)),pi=new Int8Array(n).fill(-1),ordered=[];
 let aut=0,nodes=0;
 function visit(used){
  nodes++;if(ordered.length===n){aut++;return;}
  let vertex=-1,domain=0,small=99;
  for(let i=0;i<n;i++)if(pi[i]<0){let d=0,k=0;
   for(let t=inv[i]&~used;t;t&=t-1){const j=31-Math.clz32(t&-t);
    if(ordered.some((a,p)=>co[i][a]!==co[j][pi[a]]||ordered.slice(p+1).some(b=>e[i][a][b]!==e[j][pi[a]][pi[b]])))continue;
    d|=1<<j;k++;
   }
   if(k<small){small=k;domain=d;vertex=i;}if(k===0)return;
  }
  ordered.push(vertex);for(let x=domain;x;x&=x-1){let bit=x&-x;pi[vertex]=31-Math.clz32(bit);visit(used|bit);}
  pi[vertex]=-1;ordered.pop();
 }
 visit(0);return {automorphisms:aut,nodes};
}
function classify(words){
 const orbitMap=new Map(),fixed=[],rowReports=[],shapes=[[4,4,5],[1,2,4,6],[1,1,1,1,2,7]],shapeTotal=[0,0,0],partTotal=[0,0,0];
 const count=(row,word)=>profile(word,row).cyclic_tripartites;
 for(let i=0;i<words.length;i++){
  const word=words[i],local=[],names=new Set(),aut=ordinaryAut(word);
  const runs=shapes.map((shape,k)=>{const result=enumerateSizes(word,shape,out=>{
    const z=profile(word,out);
    if(!z.multipartite||!z.bipartite_acyclic||!z.full_FDF_complement||String(z.parts)!==String(shape)||z.cyclic_tripartites===0)throw Error('invalid presentation '+i);
    const g=canonicalFDF(out),perm=out.map((_,a)=>(5*a+2)%13),changed=Array(13).fill(0);
    for(let a=0;a<13;a++)for(let b=0;b<13;b++)if(out[a]>>b&1)changed[perm[a]]|=1<<perm[b];
    if(JSON.stringify(g)!==JSON.stringify(canonicalFDF(changed)))throw Error('canonicalization relabel');
    const id=out.join(',');if(names.has(id))throw Error('duplicate within partition loop');names.add(id);
    local.push(out);fixed.push([i,id].join('\t'));
    const old=orbitMap.get(g.key);
    if(old){if(old.roster!==i)throw Error('ordinary roster duplicate');old.fixed_labelings++;}
    else {const a=out;let anchor;
      for(let x=0,t=0;x<13;x++)for(let y=x+1;y<13;y++)for(let z=y+1;z<13;z++,t++)if(!anchor&&word[t]==='1'&&(
       (a[x]>>y&1)&&(a[y]>>z&1)&&(a[z]>>x&1)||(a[x]>>z&1)&&(a[z]>>y&1)&&(a[y]>>x&1)))anchor=[x,y,z];
      if(!anchor)throw Error('missing anchor');
      orbitMap.set(g.key,{roster:i,canonical:g.key,automorphisms:g.automorphisms,distinct_rows:g.distinct_rows,
       fixed_labelings:1,cyclic_supports:count(out,word),anchor,outgoing:out});
    }
   });
   shapeTotal[k]+=result.total;partTotal[k]+=result.partitions;
   return {shape,eligible_partitions:result.partitions,positive_partitions:result.admissiblePartitions,presentations:result.total};
  });
  const fast=allTripartite(word);
  if(fast.total!==runs[0].presentations||fast.partitions!==runs[0].eligible_partitions||fast.admissiblePartitions!==runs[0].positive_partitions)throw Error('independent 3-part replay');
  rowReports.push({i,ordinary_automorphisms:aut.automorphisms,ordinary_search_nodes:aut.nodes,orientations:local.length,runs});
 }
 const orbits=Array.from(orbitMap.values()).sort((a,b)=>a.roster-b.roster||a.canonical.localeCompare(b.canonical));
 for(const g of orbits)if(g.automorphisms*g.fixed_labelings!==rowReports[g.roster].ordinary_automorphisms)throw Error('orbit-stabilizer '+g.roster);
 const summary={class_members:words.length,ordinary_types_with_presentation:rowReports.filter(r=>r.orientations).length,
  fixed_label_presentations:fixed.length,unlabeled_templates:orbits.length,
  labeled_templates:orbits.reduce((sum,g)=>sum+6227020800/g.automorphisms,0),
  twin_free_templates:orbits.filter(g=>g.distinct_rows===13).length,rigid_templates:orbits.filter(g=>g.automorphisms===1).length,
  minimum_cyclic_supports:Math.min(...orbits.map(g=>g.cyclic_supports)),maximum_cyclic_supports:Math.max(...orbits.map(g=>g.cyclic_supports)),
  shapes:shapes.map((parts,k)=>({parts,eligible_partitions:partTotal[k],presentations:shapeTotal[k]})),
  ordinary_aut_search_nodes:rowReports.reduce((s,r)=>s+r.ordinary_search_nodes,0)};
 return {summary,rows:rowReports.map(g=>JSON.stringify(g)).join('\n')+'\n',orbits:orbits.map(g=>JSON.stringify(g)).join('\n')+'\n',fixed:fixed.join('\n')+'\n'};
}
const root=process.argv[2]||'.',input=fs.readFileSync(path.join(root,'ordinary174.txt'));
if(crypto.createHash('sha1').update('blob '+input.length+'\0').update(input).digest('hex')!=='f5e08c85697be5f82cf867a77c0e66c370926f6a')throw Error('roster hash');
const r=classify(input.toString('utf8').trim().split(/\s+/));
for(const k of ['rows','orbits','fixed']){if(r[k]!==z.gunzipSync(fs.readFileSync(path.join(root,k+(k==='fixed'?'.tsv.gz':'.ndjson.gz')))).toString('utf8'))throw Error(k+' mismatch');}
if(JSON.stringify(r.summary)!==JSON.stringify(JSON.parse(fs.readFileSync(path.join(root,'summary.json'),'utf8'))))throw Error('summary mismatch');
console.log(JSON.stringify(r.summary));
