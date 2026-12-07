function classify(action,square) {
  const mul=Array.from({length:32},(_,x)=>Array.from({length:32},(_,y)=>
    (((x%16)+(x<16?1:action)*(y%16)+square*((x>>4)*(y>>4))) & 15) + ((x^y)&16)));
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
  const used=new Set([...designs.values()].flat()),perms=[];
  for(let R=0;R<32;R++){
    const P=[0];for(let t=1;t<16;t++)P.push(mul[P[t-1]][R]);
    if(new Set(P).size!==16||mul[P[15]][R]!==0)continue;
    for(let S=0;S<32;S++)if(!P.includes(S)&&mul[S][S]===P[square]&&mul[S][R]===mul[P[action]][S]){
      const f=[...P,...P.map(x=>mul[x][S])];
      if(new Set(f).size!==32)throw Error('bad automorphism');
      const q=new Map();for(const i of used){const V=parts[i].base.map(x=>f[x]).sort((u,v)=>u-v);q.set(i,index.get(encode(V)))}
      perms.push(q);
    }
  }
  const reps=[];
  while(designs.size) {
    const D=designs.values().next().value,O=new Set(perms.map(f=>D.map(x=>f.get(x)).sort((u,v)=>u-v).join(',')));
    for(const d of O)if(!designs.delete(d))throw Error('noncanonical class orbit');
    const blocks=D.flatMap(i=>[...parts[i].orbit.values()]).sort((u,v)=>encode(u)-encode(v));
    if(blocks.length!==72)throw Error('wrong block count');
    reps.push({base:D.map(i=>parts[i].base),orbit:O.size,blocks});
  }
  return {action,square,all_four_subsets:seen.size,legal_orbits:[8,16,32].map((k,i)=>[k,center[i].length]),num_automorphisms:perms.length,profiles,number_classes:reps.length,representatives:reps};
}
const configurations=[[15,0],[15,8],[7,0],[9,0]];
console.log(JSON.stringify(configurations.map(([a,b])=>classify(a,b))));
