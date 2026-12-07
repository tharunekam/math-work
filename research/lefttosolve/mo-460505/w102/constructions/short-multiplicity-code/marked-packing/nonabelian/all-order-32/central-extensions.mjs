function multiplyTableExtension(H, f) {
  const n=H.length,w=(x,y)=>x&&y ? Number((f>>BigInt((x-1)*(n-1)+y-1))&1n) : 0;
  return Array.from({length:2*n},(_,X)=>Array.from({length:2*n},(_,Y)=>{
    const x=X%n,y=Y%n;return H[x][y]+n*((Math.floor(X/n)^Math.floor(Y/n))^w(x,y));
  }));
}
function cohomology(H) {
  const n=H.length,d=(n-1)**2, unit=(x,y)=>x&&y ? 1n<<BigInt((x-1)*(n-1)+y-1):0n;
  function rowReduce(rows,v) {
    while(v){const i=v.toString(2).length-1;if(!rows.has(i)){rows.set(i,v);return true}v^=rows.get(i)}
    return false;
  }
  const eq=new Map();
  for(let x=1;x<n;x++)for(let y=1;y<n;y++)for(let z=1;z<n;z++)
    rowReduce(eq,unit(x,y)^unit(H[x][y],z)^unit(y,z)^unit(x,H[y][z]));
  const positions=[...eq.keys()].sort((a,b)=>a-b);
  function odd(x){let bit=0;while(x){x&=x-1n;bit^=1}return bit}
  const cob=new Map();
  for(let h=1;h<n;h++){
    let v=0n;
    for(let x=1;x<n;x++)for(let y=1;y<n;y++)if((+(x===h)^+(y===h)^+(H[x][y]===h)))v^=unit(x,y);
    rowReduce(cob,v);
  }
  const dimCob=cob.size,reps=[];
  for(let j=0;j<d;j++)if(!eq.has(j)){
    let v=1n<<BigInt(j);
    for(const k of positions)if(odd(eq.get(k)&v))v|=1n<<BigInt(k);
    if(rowReduce(cob,v))reps.push(v);
  }
  if(reps.length!==d-eq.size-dimCob)throw Error('linear quotient');
  return reps;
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
function generateGroups(max) {
  let groups=[[[0]]];const levels=[];
  for(let n=1;2*n<=max;n*=2) {
    const next=[],infos=[],byKey=new Map(),extensions=[];
    for(let hi=0;hi<groups.length;hi++){
      const H=groups[hi],basis=cohomology(H);let f=0n;
      for(let code=0;code<(1<<basis.length);code++){
        if(code){const changed=31-Math.clz32(code&-code);f^=basis[changed]}
        const A=multiplyTableExtension(H,f),info=elementProfiles(A);
        const bucket=byKey.get(info.key)||[];
        if(bucket.some(j=>isomorphic(A,info,next[j],infos[j])))continue;
        const j=next.length;next.push(A);infos.push(info);bucket.push(j);byKey.set(info.key,bucket);
      }
      extensions.push(2**basis.length);
    }
    levels.push({order:2*n,extension_counts:extensions,isomorphism_classes:next.length});
    groups=next;
  }
  return {levels,groups};
}
import {writeFileSync} from 'node:fs';
const census=generateGroups(32);
console.log(JSON.stringify(census));
