function multiplyTableExtension(H, f) {
  const n=H.length,w=(x,y)=>x&&y ? Number((f>>BigInt((x-1)*(n-1)+y-1))&1n) : 0;
  return Array.from({length:2*n},(_,X)=>Array.from({length:2*n},(_,Y)=>{
    const x=X%n,y=Y%n;return H[x][y]+n*((Math.floor(X/n)^Math.floor(Y/n))^w(x,y));
  }));
}
function elementProfiles(G) {
  const n=G.length,inv=G.map(r=>r.indexOf(0));
  const orders=G.map((_,x)=>{let a=0,k=0;do{a=G[a][x];k++}while(a!==0&&k<=n);if(k>n)throw Error('non-group');return k});
  const histogram=xs=>{let h={};for(const x of xs)h[x]=(h[x]||0)+1;return Object.keys(h).sort().map(k=>k+':'+h[k]).join(';')};
  const central=G.map((row,x)=>row.reduce((s,xy,y)=>s+ +(xy===G[y][x]),0));
  const profile=G.map((row,x)=>{
    const comm=G.map((_,y)=>G[G[x][y]][G[inv[x]][inv[y]]]);
    return [orders[x],central[x],orders[G[x][x]],central[G[x][x]],
            histogram(comm.map(k=>orders[k]+'-'+central[k])),
            histogram(row.map((xy,y)=>orders[y]+'-'+central[y]+'-'+orders[xy]))].join('/');
  });
  return {inv,orders,profile,key:histogram(profile)};
}
function span(G,gens) {
  const words=[0],parent=Array(G.length);
  parent[0]=[-1,-1];
  for(let i=0;i<words.length;i++)for(let j=0;j<gens.length;j++){
    const y=G[words[i]][gens[j]];
    if(parent[y]===undefined){parent[y]=[words[i],j];words.push(y)}
  }return {words,parent};
}
function isomorphic(A,info,B,target) {
  if(info.key!==target.key)return false;
  const n=A.length,opt=[...Array(n).keys()],freq=x=>target.profile.filter(p=>p===info.profile[x]).length;
  const gens=[],ranks=[];let H=span(A,gens);
  while(H.words.length<n){
    const candidates=opt.filter(x=>!H.words.includes(x)).sort((u,v)=>freq(u)-freq(v)||info.orders[v]-info.orders[u]||u-v);
    gens.push(candidates[0]);H=span(A,gens);ranks.push(H.words.length);
  }
  function find(images,used,srcSpan) {
    if(images.length===gens.length)return used.length===n;
    const j=images.length,src=gens[j];
    const step=span(A,gens.slice(0,j+1));
    for(let y=1;y<n;y++){
      if(used.includes(y)||target.profile[y]!==info.profile[src])continue;
      const list=[...images,y],map=Array(n).fill(-1);map[0]=0;let correct=true;
      for(let t=1;t<step.words.length;t++){
        const x=step.words[t],[p,k]=step.parent[x],z=B[map[p]][list[k]];
        if(target.profile[z]!==info.profile[x]){correct=false;break}
        map[x]=z;
      }
      if(!correct||new Set(step.words.map(x=>map[x])).size!==ranks[j])continue;
      for(const x of step.words)for(let k=0;k<=j;k++)if(map[A[x][gens[k]]]!==B[map[x]][list[k]]){correct=false;break}
      if(correct&&find(list,step.words.map(x=>map[x]),step.words))return true;
    }
    return false;
  }
  return find([], [0], [0]);
}

function quotientBasis(H) {
 const n=H.length,d=(n-1)**2,bits=Array.from({length:d},(_,i)=>1n<<BigInt(i));
 const index=new Map(bits.map((b,i)=>[b,i]));
 const unit=(x,y)=>x&&y?bits[(x-1)*(n-1)+y-1]:0n;
 const eq=new Map();function add(M,v){while(v){const b=v&-v,w=M.get(b);if(w===undefined){M.set(b,v);return true}v^=w}return false}
 for(let x=1;x<n;x++)for(let y=1;y<n;y++)for(let z=1;z<n;z++)
   add(eq,unit(x,y)^unit(H[x][y],z)^unit(y,z)^unit(x,H[y][z]));
 const cob=new Map();
 for(let h=1;h<n;h++){let v=0n;
   for(let x=1;x<n;x++)for(let y=1;y<n;y++)if((+(x===h)^+(y===h)^+(H[x][y]===h)))v^=unit(x,y);
   add(cob,v);
 }
 const dimension=d-eq.size-cob.size,levels=[...eq.keys()].sort((a,b)=>a<b?1:-1),reps=[];
 for(const bit of bits)if(!eq.has(bit)){
   let v=bit;for(const b of levels){let p=0,s=eq.get(b)&v;while(s){s&=s-1n;p^=1}if(p)v|=b}
   if(add(cob,v))reps.push(v);
 }
 if(reps.length!==dimension)throw Error('wrong dimension');return reps;
}
function problematicStabilizers(T) {
 const n=T.length,gens=[...new Set(T.map((r,i)=>r[i]))];
 const phi=[0],seen=new Set(phi);
 for(let i=0;i<phi.length;i++)for(const g of gens){const w=T[phi[i]][g];if(!seen.has(w)){seen.add(w);phi.push(w)}}
 const options=phi.filter(h=>h&&T[h][h]===0&&T[h].some((v,k)=>T[k][h]!==v));return options;
}
function stabilizerActions(T,candidates){
 const n=T.length,inv=T.map(r=>r.indexOf(0)),todo=new Set(candidates),out=[];
 while(todo.size){const h=todo.values().next().value,H=[0,h];
   const conjugates=[...new Set(Array.from({length:n},(_,g)=>T[T[g][h]][inv[g]]))].sort((a,b)=>a-b);
   if(conjugates.length<2||conjugates.some(x=>!todo.has(x)))throw Error('candidate set not closed under conjugation');
   for(const x of conjugates)todo.delete(x);
   const member=Array(n).fill(-1),rep=[];
   for(let x=0;x<n;x++)if(member[x]===-1){member[x]=member[T[x][h]]=rep.length;rep.push(x)}
   const perms=T.map(row=>rep.map(x=>member[row[x]]));
   if(rep.length!==32||new Set(perms.map(v=>v.join(','))).size!==n)throw Error('unfaithful');
   out.push({stabilizer:h,conjugates,permutations:perms});
 }
 return out;
}
function smallFaithfulActions(){
 // Sylow 2-subgroup of S8: four independent swaps of blocks of size 2, two independent swaps of the successive pairs of blocks, and a swap of halves.
 const perms=[];
 for(let x=0;x<128;x++)perms.push(Array.from({length:8},(_,i)=>(((i>>2)^((x>>6)&1))<<2)|((((i>>1)&1)^((x>>(4+(i>>2)))&1))<<1)|((i&1)^((x>>(i>>1))&1))));
 const labels=new Map(perms.map((p,i)=>[p.join(','),i]));
 const T=perms.map(p=>perms.map(q=>labels.get(q.map(x=>p[x]).join(','))));
 if(T.some(r=>r.some(x=>typeof x!=='number')))throw Error('not closed');
 const inverse=T.map(r=>r.indexOf(0)),all=Array.from({length:128},(_,i)=>i);
 function homKernels(G){
  const generators=[],at=new Map([[0,0]]);let depth=0;
  while(at.size<G.length){
   const x=G.find(y=>!at.has(y));generators.push(x);const queue=[...at.keys()];
   for(let j=0;j<queue.length;j++){const p=queue[j];for(let k=0;k<generators.length;k++){const q=T[p][generators[k]];if(!at.has(q)){at.set(q,at.get(p)^(1<<k));queue.push(q)}}}
  }
  const parity=z=>{z^=z>>>16;z^=z>>>8;z^=z>>>4;return (0x6996>>>(z&15))&1};
  let out=[];for(let f=1;f<(1<<generators.length);f++){const K=G.filter(x=>!parity(at.get(x)&f));if(K.length!==G.length/2)continue;
    const S=new Set(K);if(K.every(x=>K.every(y=>S.has(T[x][y]))))out.push(K)}
  return out;
 }
 const K64=homKernels(all), L32=new Map();
 for(const K of K64)for(const L of homKernels(K))L32.set(L.join(','),L);
 const GG=[all,...K64],summary=[],actions=[];
 for(const [gi,G]of GG.entries()){
  // A faithful action on some eight-element set does not require it to be transitive.
  // All subgroups of order 64 are index two; any regular case of order 32 was already ruled out.
  const involutions=G.filter(x=>x&&T[x][x]===0), stabilizers=new Map();
  if(G.length===64){for(const x of involutions)stabilizers.set([0,x].join(','),[0,x])}
  else {
    for(const x of G)if(T[x][x]&&T[T[x][x]][T[x][x]]===0){
      const K=[0,x,T[x][x],T[T[x][x]][x]].sort((a,b)=>a-b);stabilizers.set(K.join(','),K)}
    for(const x of involutions)for(const y of involutions)if(x<y&&T[x][y]===T[y][x]){
      const K=[0,x,y,T[x][y]].sort((a,b)=>a-b);stabilizers.set(K.join(','),K)}
  }
  const small=[...L32.values()].filter(L=>L.every(x=>G.includes(x)));
  const remaining=new Map(stabilizers),res={order:G.length,index:gi,all_stabilizers:stabilizers.size,conjugacy_classes:0,faithful:0,no_regular:0};
  while(remaining.size){
   const H=remaining.values().next().value;const set=new Set(H);let core=new Set(H);
   for(const g of G){const c=H.map(h=>T[T[g][h]][inverse[g]]).sort((a,b)=>a-b);remaining.delete(c.join(','));core=new Set([...core].filter(x=>c.includes(x)))}
   res.conjugacy_classes++;if(core.size!==1)continue;res.faithful++;
   if(small.some(L=>L.every(x=>!x||!set.has(x))))continue;
   res.no_regular++;
   const labels=Array(128).fill(-1),cosets=[];
   for(const x of G)if(labels[x]===-1){const v=H.map(h=>T[x][h]);for(const t of v)labels[t]=cosets.length;cosets.push(v)}
   let act=G.map(g=>cosets.map(c=>labels[T[g][c[0]]]));
   if(cosets.length!==32||new Set(act.map(f=>f.join(','))).size!==G.length)throw Error('nonfaithful');
   actions.push({subgroup:gi,stabilizer:H,permutations:act});
  }
  summary.push(res);
 }
 return {order_64_subgroups:K64.length,order_32_subgroups:L32.size,summary,actions};
}
function screenNonregular(mul,materialize) {
  const encode=B=>B.reduce((a,x)=>32*a+x,0);
  const seen=new Set(), parts=[], center=[[],[],[],[]];
  for(let a=0;a<29;a++)for(let b=a+1;b<30;b++)for(let c=b+1;c<31;c++)for(let d=c+1;d<32;d++){
    const B=[a,b,c,d];if(seen.has(encode(B))) continue;
    const orbit=new Map();
    for(const row of mul) {
      const V=B.map(x=>row[x]).sort((p,q)=>p-q);orbit.set(encode(V),V);
    }
    const seenPairs=new Set(), neighbours=new Set();
    for(const [id,V] of orbit){
      if(seen.has(id))throw Error('overlapping translated orbit');seen.add(id);
      for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
        seenPairs.add(32*V[i]+V[j]);if(!V[i])neighbours.add(V[j]);
      }
    }
    if(seenPairs.size!==6*orbit.size)continue;
    if(16*neighbours.size!==seenPairs.size)throw Error('nonregular orbit');
    if(orbit.size>72)continue;
    const k=[8,16,32,64].indexOf(orbit.size);if(k<0)throw Error('wrong stabilizer');
    center[k].push(parts.length);parts.push({base:B,orbit,mask:[...neighbours].reduce((acc,x)=>acc|(1<<x),0)});
  }
  if(seen.size!==35960)throw Error('incomplete four-subset partition');

  const records=[],profiles={};let total=0;
  function select(k,start,n,used,m,tail){
    if(!n){tail(used,m);return}
    for(let j=start;j<=center[k].length-n;j++){
      const i=center[k][j],v=parts[i].mask;if(v&m)continue;
      select(k,j+1,n-1,[...used,i],m|v,tail);
    }
  }
  for(let a=0;a<=9;a++)for(let b=0;b<=4;b++)for(let c=0;c<=2;c++)for(let d=0;d<=1;d++)
    if(a+2*b+4*c+8*d===9){
      select(0,0,a,[],0,(S,v)=>select(1,0,b,S,v,(U,w)=>select(2,0,c,U,w,(V,z)=>select(3,0,d,V,z,(W,_)=>{
        const p=[a,b,c,d].join(',');profiles[p]=(profiles[p]||0)+1;total++;
        if(materialize)records.push(W.map(i=>parts[i].base));
      }))));
    }
  return {orbit_counts:center.map(x=>x.length),profiles,total,records};
}
function scalarSeparators(caps,tri){
  const binom=n=>[1,n,n*(n-1)/2,n*(n-1)*(n-2)/6],rhs=[729,32*243,496*81,4960*27];
  const vars=[...Array.from({length:11},(_,i)=>binom(8+i)),[0,0,0,1],...[0,1,2,3].map(i=>[0,1,2,3].map(j=>+(i===j)))];
  const det=([a,b,c],[d,e,f],[g,h,i])=>a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let best;
  for(let i=0;i<vars.length;i++)for(let j=i+1;j<vars.length;j++)for(let k=j+1;k<vars.length;k++) {
    const w=[0,1,2,3].map(h=>(h%2?-1:1)*det(...[i,j,k].map(z=>vars[z].filter((_,q)=>q!==h))));
    const norm=w.reduce((g,x)=>gcd(g,Math.abs(x)),0);if(!norm)continue;
    for(const s of [-1,1]){
      const z=w.map(x=>s*x/norm);
      const dot=(a,b)=>a.reduce((u,x,i)=>u+x*b[i],0);
      const needed=dot(z,rhs)-27*tri*Math.max(z[3],0);
      const possible=caps.reduce((a,cap,n)=>a+cap*Math.max(0,dot(z,binom(n))),0);
      if(needed>possible&&(!best||z.reduce((a,b)=>a+Math.abs(b),0)<best.coefficients.reduce((a,b)=>a+Math.abs(b),0)))best={coefficients:z,needed,possible};
    }
  }
  return best||null;
}
function wholeBlockCuts(T,rep) {
  const pop=x=>{x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
  const mask=b=>b.reduce((m,x)=>m|1<<x,0),orbits=rep.generators.map(b=>[...new Set(T.map(row=>mask(b.map(x=>row[x]))))]), B=Int32Array.from(orbits.flat());
  if(B.length!==72||new Set(B).size!==72)throw Error('blocks');
  const pair=Array.from({length:32},()=>new Uint8Array(32));
  for(const b of B)for(let x=0;x<32;x++)if((b>>>x)&1)for(let y=x+1;y<32;y++)if((b>>>y)&1)pair[x][y]=1;
  let tri=0;for(let x=0;x<32;x++)for(let y=x+1;y<32;y++)for(let z=y+1;z<32;z++)if(!pair[x][y]&&!pair[x][z]&&!pair[y][z])tri++;
  const cnt=Array(19).fill(0),cap=Array(19).fill(0);let nodes=0,multiplicity=0;
  function dfs(Y,N) {
    nodes++;
    for(;;){
      const yy=Y,nn=N;
      for(let i=0;i<72;i++){
        const b=B[i],active=Y&b,absent=N&b,ny=pop(active);
        if(ny===3){if(absent)return;Y|=b}
        else if(ny===2&&pop(absent)===1)N|=b&~(Y|N);
      }
      if(pop(Y)>18||pop(N)>22)return;
      if(yy===Y&&nn===N)break;
    }
    const free=~(Y|N);
    if(free){const t=free&-free;dfs(Y|t,N);dfs(Y,N|t);return}
    const n=pop(Y);if(n<10)return;
    let nfull=0,dis=false;const F=[];
    for(let i=0;i<72;i++){const b=B[i];if((b&Y)===b){nfull++;if(!dis){for(const other of F)if(!(other&b)){dis=true;break}F.push(b)}}}
    if(nfull!==n-8)return;
    cnt[n]+=multiplicity;cap[n]+=multiplicity*(dis?1:3);
  }
  for(const orbit of orbits){multiplicity=orbit.length;dfs(orbit[0],0)}
  let maximum=0;
  for(let n=10;n<=18;n++){
    if(cnt[n]%(n-8)||cap[n]%(n-8))throw Error('bad double-count');
    cnt[n]/=n-8;cap[n]=Math.min(729,cap[n]/(n-8));maximum+=cap[n]*Math.max(0,n*(n-8)*(n-13)/6);
  }
  cap[8]=cap[9]=729;
  const candidates=scalarSeparators(cap,tri);
  return {uncovered_triangles:tri,nodes,known_cut_counts_from_10:cnt.slice(10),multiplicity_caps_from_8:cap.slice(8),certificate:candidates};
}
function sylowEight(){return Array.from({length:128},(_,x)=>Array.from({length:8},(_,i)=>(((i>>2)^((x>>6)&1))<<2)|((((i>>1)&1)^((x>>(4+(i>>2)))&1))<<1)|((i&1)^((x>>(i>>1))&1))));}

function allSmallSubgroups(perms) {
 const by=new Map(perms.map((p,i)=>[p.join(','),i])),T=perms.map(p=>perms.map(q=>by.get(q.map(x=>p[x]).join(','))));
 let remaining=[{H:[0],gen:[]}];const visited=new Map([['0',remaining[0]]]);
 for(let i=0;i<remaining.length;i++){const {H,gen}=remaining[i],cosets=new Set(H);
  for(let x=0;x<perms.length;x++)if(!cosets.has(x)){
   for(const h of H)cosets.add(T[h][x]);
   const U=new Set([0]),gs=gen.concat(x);for(const y of U)for(const g of gs)U.add(T[y][g]);
   const V=[...U].sort((a,b)=>a-b),id=V.join(',');
   if(!visited.has(id)){const w={H:V,gen:gs};visited.set(id,w);remaining.push(w)}
  }
 }
 const trans=remaining.filter(o=>new Set(o.H.map(i=>perms[i][0])).size===8).map(o=>o.H);
 const minimal=trans.filter(G=>!trans.some(H=>H.length<G.length&&H.every(x=>G.includes(x))));
 return {total:remaining.length,transitive:trans,minimum:minimal};
}
function generatingSubset(T,G){
  const span=(gen)=>{const U=new Set([0]);for(const x of U)for(const y of gen)U.add(T[x][y]);return U};
  const phi=[...span([...new Set(G.map(x=>T[x][x]))])],base=[],used=new Set(phi);
  for(const x of G)if(!used.has(x)){
    base.push(x);const next=span([...phi,...base]);used.clear();for(const y of next)used.add(y);
  }
  if(span(base).size!==G.length)throw Error('omitted a generator');
  return {phi,base};
}
function eightRepresentativeGroups(perms,minimum){
 const T=perms.map(p=>perms.map(q=>perms.findIndex(t=>t.join('')===q.map(x=>p[x]).join(''))));
 const lookup=new Map(perms.map((p,i)=>[p.join(''),i])),remaining=new Set(minimum.map(q=>q.join(','))),out=[];
 const s8=[];function fill(v,m){if(v.length===8){s8.push(v);return}for(let j=0;j<8;j++)if(!(m&(1<<j)))fill([...v,j],m|1<<j)}fill([],0);
 for(const H of minimum){
  if(!remaining.has(H.join(',')))continue;const {base}=generatingSubset(T,H);let n=0;
  for(const s of s8){const inv=[];s.forEach((x,j)=>{inv[x]=j});
   function tr(g){let str='';for(let k=0;k<8;k++)str+=s[perms[g][inv[k]]];return lookup.get(str)}
   if(base.some(x=>tr(x)===undefined))continue;
   const images=H.map(tr).sort((a,b)=>a-b).join(',');if(remaining.delete(images))n++;
  }out.push({indices:H,base,conjugate_count:n});
 }
 if(remaining.size)throw Error('uncovered small subgroup');return out;
}

function groupCodes(R) {
 const cardinal=x=>{let n=0;for(;x;x&=x-1)n++;return n};
 const action=R.map(p=>Array.from({length:256},(_,x)=>{let m=0;for(let i=0;i<8;i++)if((x>>>i)&1)m|=1<<p[i];return m}));
 function extend(elements,v){const basis=new Map();
  const insert=x=>{while(x){const b=x&-x;if(!basis.has(b)){basis.set(b,x);break}x^=basis.get(b)}};
  for(const u of elements)insert(u);for(const perm of action)insert(perm[v]);
  let out=[0];for(const u of basis.values())out=out.concat(out.map(x=>x^u));return out.sort((a,b)=>a-b);
 }
 const codes=[[0,255]],seen=new Set(['0,255']);let table=[];
 for(let j=0;j<codes.length;j++){
   const K=codes[j],space=new Set(K),possible=[];
   for(let m=0;m<256;m++)if(cardinal(m)===4&&K.every(v=>cardinal(v&m)!==1))possible.push(m);
   table.push({elements:K,supports:possible});
   if(!possible.length)continue; // imposing further kernel vectors cannot restore a destroyed support
   const tested=new Set();
   for(let v=1;v<255;v++)if(!space.has(v)&&!tested.has(v)){
     for(const u of K)for(const p of action)tested.add(u^p[v]);
     const L=extend(K,v),k=L.join(',');if(!seen.has(k)){seen.add(k);codes.push(L)}
   }
 }
 return table;
}
function unorderedGaugeAudit(R, base, codes){
 const key=p=>p.join(''),by=new Map(R.map((p,i)=>[key(p),i])),prod=R.map(p=>R.map(q=>by.get(key(q.map(x=>p[x])))));
 const act=R.map(p=>Uint8Array.from({length:256},(_,v)=>{let m=0;for(let i=0;i<8;i++)if((v>>>i)&1)m|=1<<p[i];return m}));
 const queue=[];
 for(const q of codes){
  const K=q.elements;if(R.length*K.length<64||!q.supports.length)continue;
  let insufficient=false;
  for(let i=0;i<8;i++){
   let union=0;for(const m of q.supports)if(m&(1<<i))union|=m;
   if(union.toString(2).replaceAll('0','').length<7)insufficient=true;
  }if(insufficient)continue;
  const canon=Uint8Array.from({length:256},(_,x)=>Math.min(...K.map(v=>v^x)));
  const opts=[...new Set(canon)],d=base.length,gauge=[...new Set(Array.from({length:256},(_,b)=>base.reduce((v,g,j)=>v|(canon[b^act[g][b]]<<(8*j)),0)))];
  let nChecked=0,nClosed=0,nMinimal=0;
  const certificates=[];
  const visit=(tuple,depth,raw)=>{
   if(depth!==d){for(const v of opts)visit([...tuple,v],depth+1,raw|(v<<(8*depth)));return}
   
   nChecked++;
   const f=new Int16Array(R.length).fill(-1),todo=[0];f[0]=0;
   for(let i=0;i<todo.length;i++){const h=todo[i];for(let j=0;j<d;j++){
    const g=base[j],p=prod[h][g],n=canon[f[h]^act[h][tuple[j]]];
    if(f[p]<0){f[p]=n;todo.push(p)}else if(f[p]!==n)return
   }}
   if(todo.length!==R.length)throw Error('bad generators');nClosed++;
   const mul=(a,b)=>(prod[a>>>8][b>>>8]<<8)|((a&255)^act[a>>>8][b&255]);
   const Q=todo.flatMap(h=>K.map(k=>(h<<8)|(f[h]^k))),squares=[...new Set(Q.map(x=>mul(x,x)))],phi=new Set([0]);
   for(const v of phi)for(const w of squares)phi.add(mul(v,w));
   for(const v of Q)if(R[v>>>8][0]===0&&!(v&1)&&!phi.has(v))return;
   nMinimal++;
   const canonical=Math.min(...gauge.map(g=>g^raw));
   if(!certificates.some(r=>r.canonical===canonical))certificates.push({canonical,generator_flips:tuple.map((_,j)=>(canonical>>>(8*j))&255),order:Q.length});
  };
  visit([],0,0);queue.push({kernel:K,gauge_reduced_tuples:nChecked,valid_cocycles:nClosed,minimal_actions:nMinimal,certificates});
 }
 return queue;
}
function allInvariantKernels(R) {
 const eps=R.map(p=>Array.from({length:256},(_,x)=>{let m=0;for(let j=0;j<8;j++)if((x>>>j)&1)m|=1<<p[j];return m}));
 const support=Array.from({length:256},(_,i)=>i).filter(x=>x.toString(2).replaceAll('0','').length===4);
 const kernels=[];let subspaces=0;
 for(let piv=0;piv<128;piv++){
  const ps=[],slots=[];
  for(let i=0;i<7;i++)if(piv&(1<<i)){ps.push(i);for(let j=0;j<i;j++)if(!(piv&(1<<j)))slots.push([ps.length-1,j])}
  for(let code=0;code<(1<<slots.length);code++){
   const basis=ps.map(i=>1<<i);for(let j=0;j<slots.length;j++)if(code&(1<<j)){const [r,b]=slots[j];basis[r]|=1<<b}
   let E=[0];for(const b of basis)E=E.concat(E.map(u=>u^b));let K=E.concat(E.map(u=>u^255));subspaces++;
   if(K.length*R.length<64)continue;const M=new Set(K);
   if(eps.some(T=>basis.some(v=>!M.has(T[v]))))continue;
   const allowed=support.filter(S=>K.every(x=>{const y=x&S;return !y||!!(y&(y-1))}));
   let ok=true;for(let i=0;i<8;i++){
    let union=0;for(const m of allowed)if(m&(1<<i))union|=m;
    if(union.toString(2).replaceAll('0','').length<7)ok=false;
   }if(ok)kernels.push(K.sort((a,b)=>a-b).join(','));
  }
 }
 return {subspaces,kernels:kernels.sort()};
}
function liftPermutations(R,base,K,tuple) {
 const perm=new Map(R.map((p,i)=>[p.join(''),i])),mul=R.map(p=>R.map(q=>perm.get(q.map(x=>p[x]).join('')))),f=new Int16Array(R.length).fill(-1),stack=[0];f[0]=0;
 const move=(p,v)=>{let m=0;for(let i=0;i<8;i++)if((v>>>i)&1)m|=1<<p[i];return m};
 const canon=x=>Math.min(...K.map(y=>x^y));
 for(let i=0;i<stack.length;i++)for(let j=0;j<base.length;j++){const p=stack[i],q=mul[p][base[j]],c=canon(f[p]^move(R[p],tuple[j]));
   if(f[q]<0){f[q]=c;stack.push(q)}else if(f[q]!==c)throw Error('not cocycle')}
 return R.flatMap((p,i)=>K.map(v=>Array.from({length:16},(_,x)=>2*p[x>>1]+((x&1)^(((f[i]^v)>>>p[x>>1])&1)))));
}
function quotientDesigns(P,materialize) {
 const visited=new Set(),orbits=[],rawCounts={};
 const C=B=>B.reduce((s,x)=>s|(1<<x),0),points=m=>Array.from({length:16},(_,i)=>i).filter(i=>(m>>>i)&1);
 let universe=0;
 for(let a=0;a<13;a++)for(let b=a+1;b<14;b++)for(let c=b+1;c<15;c++)for(let d=c+1;d<16;d++){
  if(new Set([a>>1,b>>1,c>>1,d>>1]).size!==4)continue;universe++;
  const x=[a,b,c,d];if(visited.has(C(x)))continue;
  const O=[...new Set(P.map(p=>C(x.map(i=>p[i]))))].sort((p,q)=>p-q);for(const m of O)visited.add(m);
  if(O.length>32)continue;const adj=new Uint8Array(16),trip=new Set();let ok=true;
  for(const m of O)if(m&1){const L=points(m).filter(x=>x!==0);
    for(const v of L)if(++adj[v]>2)ok=false;
    for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){const k=16*L[i]+L[j];if(trip.has(k))ok=false;trip.add(k)}
  }
  if(ok){orbits.push({base:x,length:O.length,adj,trip:[...trip]});rawCounts[O.length]=(rawCounts[O.length]||0)+1}
 }
 if(universe!==1120||visited.size!==1120)throw Error('incomplete support universe');
 orbits.sort((u,v)=>u.length-v.length);const suffix=new Int32Array(orbits.length+1);
 for(let j=orbits.length-1;j>=0;j--)suffix[j]=suffix[j+1]+orbits[j].length;
 const pairs=new Uint8Array(16),trips=new Uint8Array(256),out=[];let n=0;
 function search(first,left,chosen){
  if(!left){n++;if(materialize)out.push(chosen.map(i=>orbits[i].base));return}
  if(suffix[first]<left)return;
  for(let i=first;i<orbits.length;i++){const r=orbits[i];if(r.length>left)break;
   if(r.trip.some(v=>trips[v])||r.adj.some((v,j)=>v+pairs[j]>2))continue;
   for(let t=0;t<16;t++)pairs[t]+=r.adj[t];for(const t of r.trip)trips[t]=1;
   search(i+1,left-r.length,[...chosen,i]);
   for(let t=0;t<16;t++)pairs[t]-=r.adj[t];for(const t of r.trip)trips[t]=0;
  }
 }
 search(0,32,[]);return {eligible_orbits:rawCounts,designs:n,records:out};
}

function faithfulEightQuotients(transitive) {
 const perms=[];
 for(let x=0;x<128;x++)perms.push(Array.from({length:8},(_,i)=>(((i>>2)^((x>>6)&1))<<2)|((((i>>1)&1)^((x>>(4+(i>>2)))&1))<<1)|((i&1)^((x>>(i>>1))&1))));
 const labels=new Map(perms.map((p,i)=>[p.join(','),i]));
 const T=perms.map(p=>perms.map(q=>labels.get(q.map(x=>p[x]).join(','))));
 if(T.some(r=>r.some(x=>typeof x!=='number')))throw Error('not closed');
 const inverse=T.map(r=>r.indexOf(0)),all=Array.from({length:128},(_,i)=>i);
 function homKernels(G){
  const generators=[],at=new Map([[0,0]]);let depth=0;
  while(at.size<G.length){
   const x=G.find(y=>!at.has(y));generators.push(x);const queue=[...at.keys()];
   for(let j=0;j<queue.length;j++){const p=queue[j];for(let k=0;k<generators.length;k++){const q=T[p][generators[k]];if(!at.has(q)){at.set(q,at.get(p)^(1<<k));queue.push(q)}}}
  }
  const parity=z=>{z^=z>>>16;z^=z>>>8;z^=z>>>4;return (0x6996>>>(z&15))&1};
  let out=[];for(let f=1;f<(1<<generators.length);f++){const K=G.filter(x=>!parity(at.get(x)&f));if(K.length!==G.length/2)continue;
    const S=new Set(K);if(K.every(x=>K.every(y=>S.has(T[x][y]))))out.push(K)}
  return out;
 }

 const out=[];
 for(const G of transitive)if(G.length>=64){
  const point=G.filter(g=>perms[g][0]===0);
  const squares=[...new Set(G.map(g=>T[g][g]))],phi=new Set([0]);
  for(const x of phi)for(const y of squares)phi.add(T[x][y]);
  for(const H of homKernels(point))if(H.every(x=>phi.has(x))){
    const member=Array(128).fill(-1),seen=Array(8).fill(0),reps=Array(16);
    for(const x of G)if(member[x]===-1){
      const part=perms[x][0],slot=2*part+seen[part]++;if(seen[part]>2)throw Error('oversized quotient cell');
      reps[slot]=x;for(const h of H)member[T[x][h]]=slot;
    }
    const U=G.map(g=>reps.map(x=>member[T[g][x]]));
    if(new Set(U.map(p=>p.join(','))).size!==G.length||new Set(U.map(p=>p[0])).size!==16)throw Error('wrong homogeneous space');
    out.push({group:G,stabilizer:H,permutations:U});
  }
 }
 return out;
}
function literalQuotient(P){
 const triples=a=>a.flatMap((x,i)=>a.slice(i+1).flatMap((y,k)=>a.slice(i+k+2).map(z=>[x,y,z])));
 const pairId=new Map(),tripleId=new Map();
 for(let i=0;i<16;i++)for(let j=i+1;j<16;j++){pairId.set(16*i+j,pairId.size);for(let k=j+1;k<16;k++)tripleId.set(256*i+16*j+k,tripleId.size)}
 const all=new Map();const key=a=>a.reduce((s,x)=>s|(1<<x),0);
 for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++)for(let d=c+1;d<16;d++)
  if(new Set([a>>1,b>>1,c>>1,d>>1]).size===4)all.set(key([a,b,c,d]),[a,b,c,d]);
 const cand=[];
 while(all.size){const seed=all.values().next().value,O=new Map();for(const p of P){const q=seed.map(x=>p[x]).sort((s,t)=>s-t);O.set(key(q),q)}
   for(const m of O.keys())if(!all.delete(m))throw Error('intersecting orbit partition');if(O.size>32)continue;
   let U=0n,D=0n,V=0n,ok=true;
   for(const q of O.values()){
    for(const [i,j,k]of triples(q)){const v=1n<<BigInt(tripleId.get(256*i+16*j+k));if(V&v)ok=false;V|=v}
    for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const v=1n<<BigInt(pairId.get(16*q[i]+q[j]));if(D&v)ok=false;D|=U&v;U|=v}
   }if(ok)cand.push({length:O.size,U,D,V});
 }
 const memo=[];let max=0,at32=0;const rec=(i,k,U,D,V)=>{
  max=Math.max(max,k);if(k===32){at32++;return}
  for(let j=i;j<cand.length;j++){const a=cand[j];if(a.length+k>32||(a.U&D)||(a.D&U)||(V&a.V))continue;
   rec(j+1,k+a.length,U|a.U,D|a.D|(U&a.U),V|a.V)}
 };rec(0,0,0n,0n,0n);return {max_below_or_at_32:max,admissible_selections_of_32:at32};
}
function searchOrder64(groups) {
 const qualified=[],metadata=[],buckets=new Map(),all=[];
 let extensions=0;
 for(const [hid,H] of groups.entries()){
  if(H.every((r,x)=>r.every((v,y)=>v===H[y][x])))continue;
  const basis=quotientBasis(H);let f=0n;
  for(let j=0;j<2**basis.length;j++){
   extensions++;if(j)f^=basis[31-Math.clz32(j&-j)];
   const T=multiplyTableExtension(H,f),values=problematicStabilizers(T);if(!values.length)continue;
   const info=elementProfiles(T),bucket=buckets.get(info.key)||[];
   if(bucket.some(i=>isomorphic(T,info,qualified[i].table,metadata[i])))continue;
   bucket.push(qualified.length);buckets.set(info.key,bucket);metadata.push(info);qualified.push({quotient:hid,cocycle_hex:f.toString(16),values,table:T});
  }
 }
 let total=0,actionCount=0;
 for(const [i,q]of qualified.entries()){
  const actions=stabilizerActions(q.table,q.values);
  actionCount+=actions.length;
  for(const a of actions){
   const s=screenNonregular(a.permutations,true);total+=s.total;
   const solutions=s.records.map(gens=>wholeBlockCuts(a.permutations,{generators:gens}));
   if(solutions.some(x=>!x.certificate))throw Error('unsolved order-64 scalar case');
   all.push({group:i,quotient:q.quotient,stabilizer:a.stabilizer,abstract_marked_packings:s.total,strict_moments:solutions.length});
  }
 }
 return {evaluated_extensions:extensions,group_candidates:qualified.length,point_stabilizer_classes:actionCount,abstract_packings:total,actions:all};
}
function searchFaithful32() {
 const census=smallFaithfulActions(),data=[];let total=0;
 for(const [i,a]of census.actions.entries()){
  const s=screenNonregular(a.permutations,true);total+=s.total;
  const checks=s.records.map(gens=>wholeBlockCuts(a.permutations,{generators:gens}));
  if(checks.some(x=>!x.certificate))throw Error('unresolved faithful-eight action');
  data.push({action:i,nonregular_packings:s.total,strict_moments:checks.length});
 }
 return {subgroups64:census.order_64_subgroups,subgroups32:census.order_32_subgroups,nonregular_actions:census.actions.length,abstract_packings:total,actions:data};
}
function searchQuotient() {
 const perms=sylowEight(),survey=allSmallSubgroups(perms);
 // Both lists are sorted for reproducible representatives; the finite S8 orbit check is exhaustive.
 const order=survey.minimum.slice().sort((a,b)=>b.length-a.length||a.join(',').localeCompare(b.join(','),'en'));
 const reps=eightRepresentativeGroups(perms,order),data=[],hist={},tally={};let examined=0,admissible=0,preSymmetry=0;
 function check(P){
  const a=quotientDesigns(P,false),b=literalQuotient(P);
  if(a.designs!==b.admissible_selections_of_32||a.designs!==0)throw Error('a surviving paired quotient design');
  examined++;hist[b.max_below_or_at_32]=(hist[b.max_below_or_at_32]||0)+1;tally[P.length]=(tally[P.length]||0)+1;
 }
 for(const r of reps){
  const R=r.indices.map(j=>perms[j]),base=r.base.map(j=>r.indices.indexOf(j));
  const codes=groupCodes(R),covers=unorderedGaugeAudit(R,base,codes),independent=allInvariantKernels(R);
  const keys=covers.map(q=>q.kernel.join(',')).sort();
  if(JSON.stringify(keys)!==JSON.stringify(independent.kernels))throw Error('kernel census mismatch');
  let count=0;for(const q of covers){preSymmetry+=q.minimal_actions;
   for(const v of q.certificates){count++;check(liftPermutations(R,base,q.kernel,v.generator_flips))}
  }data.push({order:R.length,minimum_generators:base.length,conjugate_subgroups:r.conjugate_count,invariant_kernel_subspaces:keys.length,quotient_actions:count});
 }
 const faithful=faithfulEightQuotients(survey.transitive);
 for(const q of faithful)check(q.permutations);
 const reference=Array.from({length:16},(_,g)=>Array.from({length:16},(_,j)=>{const x=(j>>1)+8*(j&1),y=(x+g)%16;return 2*(y%8)+(y>>3)}));
 const a=quotientDesigns(reference,false).designs,b=literalQuotient(reference).admissible_selections_of_32;
 if(a!==140||b!==140)throw Error('positive control failed');
 return {all_subgroups_of_W8:survey.total,transitive_subgroups:survey.transitive.length,minimal_transitive_subgroups:survey.minimum.length,small_groups:reps.length,
         matching_kernel_cases:data,matching_kernel_lifts_before_gauge:preSymmetry,faithful_matching_cases:faithful.length,quotient_actions:examined,orders:tally,maximum_block_inventories:hist,remaining_32_block_quotients:0,positive_control:a};
}

function developed(T,gens){
  const seen=new Map();for(const b of gens)for(const row of T){const v=b.map(x=>row[x]).sort((p,q)=>p-q);seen.set(v.join(','),v)}
  if(seen.size!==72)throw Error('72 blocks');return [...seen.values()].sort((v,w)=>v[0]-w[0]||v[1]-w[1]||v[2]-w[2]||v[3]-w[3]);
}

function verifyClassification(G,R,counts,first,second,maps,last,cyclic,binary,mixed){
 const tt=fn=>Array.from({length:32},(_,i)=>Array.from({length:32},(_,j)=>fn(i,j)));
 const blocks=new Map(),excluded=new Set(),weight=new Map();
 for(const c of mixed){const id='mixed-'+c.group+'-'+c.id;blocks.set(id,c.blocks);excluded.add(id)}
 for(const c of cyclic.classes){const id='cyclic-'+c.id;blocks.set(id,developed(tt((x,y)=>(x+y)&31),[cyclic.forced_short_orbit_base,...c.full_bases]));excluded.add(id)}
 for(const c of binary.GL_classes){const id='binary-'+c.id;blocks.set(id,developed(tt((x,y)=>x^y),c.binary_lines.map(b=>[0,...b])));excluded.add(id)}
 const actual=G.map((T,i)=>T.some((r,x)=>r.some((v,y)=>v!==T[y][x]))?i:-1).filter(i=>i>=0);
 if(G.length!==51||actual.length!==44||actual.join(',')!==counts.map(x=>x.group).join(','))throw Error('group table domains');
 const rec=counts.filter(x=>x.labelled_packings);
 if(rec.map(x=>x.group).join(',')!==R.map(x=>x.group).join(','))throw Error('missing positive groups');
 let cubic=0,degree3=0;
 const binom=n=>[1,n,n*(n-1)/2,n*(n-1)*(n-2)/6],dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 for(let s=0;s<R.length;s++){
  const q=R[s],T=G[q.group];
  if(q.group!==first[s].group||q.group!==second[s].group||q.classes.length!==first[s].classes.length||q.classes.length!==second[s].classes.length)throw Error('case alignment');
  let labelled=0;
  for(let j=0;j<q.classes.length;j++){
   const c=q.classes[j],id=q.group+'-'+j;weight.set(id,c.labelled_orbit);labelled+=c.labelled_orbit;
   blocks.set(id,developed(T,c.generators));const f=first[s].classes[j],m=second[s].classes[j];
   const need=1728-27*f.uncovered_triangles,cap=f.high_multiplicity_caps.reduce((t,x,i)=>{const n=i+14;return t+x*n*(n-8)*(n-13)/6},0);
   if(need!==f.required_cubic_lower||cap!==f.cubic_upper||f.excluded!==(cap<need))throw Error('invalid direct cubic');
   if(f.excluded){if(m!==null)throw Error('overlapping finite sweeps');excluded.add(id);cubic++;continue}
   if(!m||m.uncovered_triangles!==f.uncovered_triangles)throw Error('missing degree-three input');
   if(m.certificate){
    const w=m.certificate.coefficients,needed=dot(w,[729,7776,40176,133920])-27*m.uncovered_triangles*Math.max(0,w[3]);
    const maximum=m.multiplicity_caps_from_8.reduce((u,x,i)=>u+x*Math.max(0,dot(w,binom(i+8))),0);
    if(needed!==m.certificate.needed||maximum!==m.certificate.possible||needed<=maximum)throw Error('scalar certificate');
    excluded.add(id);degree3++;
   }
  }
  if(labelled!==rec[s].labelled_packings)throw Error('wrong labelled coverage');
 }
 const mask=b=>b.reduce((m,x)=>m|(1<<x),0);
 const canonical=b=>b.map(mask).sort((x,y)=>(x>>>0)-(y>>>0)).join(',');
 const lastId=last.group+'-'+last.action_class;
 if(canonical(blocks.get(lastId))!==canonical(last.blocks)||last.maximum_cubic!==568||last.forced_cubic!==1728)throw Error('wrong final design');
 // check-last-regular-class.mjs independently verifies the complete incidence proof for this seed.
 for(const r of maps){
  const m=r.point_map;
  if(m.length!==32||new Set(m).size!==32||m.some(x=>x<0||x>=32||!Number.isInteger(x)))throw Error('invalid bijection');
  if(canonical(blocks.get(r.source).map(b=>b.map(x=>m[x])))!==canonical(blocks.get(r.target)))throw Error('incorrect map '+r.source);
 }
 function propagate(){
  let done=false;while(!done){done=true;for(const {source,target} of maps){
    if(excluded.has(source)&&!excluded.has(target)){excluded.add(target);done=false}
    if(excluded.has(target)&&!excluded.has(source)){excluded.add(source);done=false}
  }}
 }
 propagate();
 const lastBatch=[...weight.keys()].filter(id=>!excluded.has(id));
 if(lastBatch.length!==6||lastBatch.reduce((n,id)=>n+weight.get(id),0)!==320)throw Error('unexpected last stratum');
 excluded.add(lastId);propagate();
 const unsolved=[...weight.keys()].filter(id=>!excluded.has(id));
 if(unsolved.length)throw Error('unproved action classes '+unsolved.join(','));
 return {groups:actual.length,groups_without_abstract_packings:actual.length-rec.length,classes:weight.size,labelled:[...weight.values()].reduce((a,b)=>a+b,0),cubic,additional_bounded_moments:degree3,point_permutations:maps.length,last_incidence_type:lastId,last_classes:lastBatch,remaining_action_classes:0};
}

import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const groups=read('./group-census.json').groups;
const mode=process.argv[2]||'all';
if(!['quotient','faithful-eight','order-64','all'].includes(mode))throw Error('choose quotient, faithful-eight, order-64, or all');
if(mode==='quotient')console.log(JSON.stringify(searchQuotient(),null,2));
if(mode==='faithful-eight')console.log(JSON.stringify(searchFaithful32(),null,2));
if(mode==='order-64')console.log(JSON.stringify(searchOrder64(groups),null,2));
if(mode==='all'){
 const regular=verifyClassification(groups,read('./nonabelian-representatives.json'),read('./nonabelian-packing-counts.json'),read('./whole-block-cubic.json'),read('./whole-block-degree-three.json'),read('./incidence-transfers.json'),read('./last-regular-class.json'),read('../../cyclic-all/regular-cyclic-32-certificates.json'),read('../../binary-five/binary-partial-spreads.json'),read('../../abelian-five/representative-blocks.json'));
 const faithful_eight=searchFaithful32(),minimal_order64=searchOrder64(groups),central_quotient=searchQuotient();
 console.log(JSON.stringify({regular,faithful_eight,minimal_order64,central_quotient,result:'No point-transitive permutation group preserves a geometric 32-mark equality packing.'},null,2));
}
