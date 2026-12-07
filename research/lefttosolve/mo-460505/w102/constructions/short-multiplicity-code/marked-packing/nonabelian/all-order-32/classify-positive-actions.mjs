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

function automorphisms(A) {
  const info=elementProfiles(A),n=A.length,candidates=[...Array(n).keys()];
  const freq=x=>info.profile.filter(q=>q===info.profile[x]).length;
  const gens=[],steps=[];let sub=span(A,gens);
  while(sub.words.length<n) {
    const options=candidates.filter(x=>!sub.words.includes(x)).sort((u,v)=>freq(u)-freq(v)||info.orders[v]-info.orders[u]||u-v);
    gens.push(options[0]);sub=span(A,gens);steps.push(sub);
  }
  const autos=[];
  function visit(images,used) {
    const j=images.length,source=gens[j],step=steps[j];
    for(let y=1;y<n;y++){
      if(used.includes(y)||info.profile[y]!==info.profile[source])continue;
      const img=[...images,y],map=Array(n).fill(-1);map[0]=0;
      let ok=true;
      for(let t=1;t<step.words.length;t++){
        const x=step.words[t],[p,k]=step.parent[x],z=A[map[p]][img[k]];
        if(info.profile[z]!==info.profile[x]){ok=false;break}map[x]=z;
      }
      if(!ok||new Set(step.words.map(x=>map[x])).size!==step.words.length)continue;
      for(const x of step.words)for(let k=0;k<=j;k++)if(map[A[x][gens[k]]]!==A[map[x]][img[k]]){ok=false;break}
      if(!ok)continue;
      if(j+1===gens.length)autos.push(map);
      else visit(img,step.words.map(x=>map[x]));
    }
  }
  visit([],[0]);return autos;
}
function classifyTable(mul) {
  const encode=B=>B.reduce((a,x)=>32*a+x,0);
  const seen=new Set(), parts=[], center=[[],[],[]];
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
    const k=[8,16,32].indexOf(orbit.size);if(k<0)throw Error('wrong stabilizer');
    center[k].push(parts.length);parts.push({base:B,orbit,mask:[...neighbours].reduce((acc,x)=>acc|(1<<x),0)});
  }
  if(seen.size!==35960)throw Error('incomplete four-subset partition');
  const designs=new Map(),profiles={};
  const choose=(start,amount,ids,mask,used,done)=>{
    if(!amount){done(mask,used);return}
    for(let j=start;j<=ids.length-amount;j++){
      const i=ids[j],m=parts[i].mask;
      if(!(mask&m))choose(j+1,amount-1,ids,mask|m,[...used,i],done);
    }
  };
  for(let a=0;a<=9;a++)for(let b=0;b<=4;b++)for(let c=0;c<=2;c++){
    if(a+2*b+4*c!==9)continue;
    choose(0,a,center[0],0,[],(m,X)=>choose(0,b,center[1],m,X,(n,Y)=>choose(0,c,center[2],n,Y,(_,D)=>{
      const d=D.sort((x,y)=>x-y);designs.set(d.join(','),d);
      const p=[a,b,c].join(',');profiles[p]=(profiles[p]||0)+1;
    })));
  }
  const index=new Map();for(let j=0;j<parts.length;j++)for(const k of parts[j].orbit.keys())index.set(k,j);

  const used=new Set([...designs.values()].flat()),perms=automorphisms(mul).map(f=>{
    const q=new Map();
    for(const i of used){const V=parts[i].base.map(x=>f[x]).sort((u,v)=>u-v);q.set(i,index.get(encode(V)))}
    return q;
  });
  const reps=[];
  while(designs.size) {
    const D=designs.values().next().value,O=new Set(perms.map(f=>D.map(x=>f.get(x)).sort((u,v)=>u-v).join(',')));
    for(const d of O)if(!designs.delete(d))throw Error('noncanonical class orbit');
    const blocks=D.flatMap(i=>[...parts[i].orbit.values()]).sort((u,v)=>encode(u)-encode(v));
    if(blocks.length!==72)throw Error('wrong block count');
    reps.push({base:D.map(i=>parts[i].base),orbit:O.size,blocks});
  }

  return {automorphisms:perms.length,profiles,classes:reps.map(r=>({generators:r.base,labelled_orbit:r.orbit})),number_classes:reps.length};
}
import {readFileSync} from 'node:fs';
const groups=JSON.parse(readFileSync(process.argv[2],'utf8')).groups;
const counts=JSON.parse(readFileSync(process.argv[3],'utf8'));
const results=counts.filter(r=>r.labelled_packings).map(r=>({group:r.group,...classifyTable(groups[r.group])}));
console.log(JSON.stringify(results));
