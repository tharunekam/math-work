function replay(packet) {
  const edges=[[0,1],[2,3],[0,4],[2,4],[0,5],[3,5],[1,6],[2,6],[1,7],[3,7],[8,12],[8,13],[9,11],[9,13],[10,11],[10,12],[0,12],[0,13],[1,9],[1,10],[2,9],[2,12],[3,10],[3,13],[4,8],[4,11],[5,8],[5,11],[6,8],[6,11],[7,8],[7,11],[4,14],[4,15],[5,14],[5,15],[6,14],[6,15],[7,14],[7,15],[9,14],[12,14],[10,15],[13,15]];
  const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
  const point=(d,n)=>{const h=n.reduce((v,t)=>gcd(v,t),d);return [d/h,n.map(v=>v/h)]};
  function vector(kind,spec){
    const [D,x,y,z]=spec.map(BigInt);
    let u,v,c,d,m;
    if(kind==='A1') [u,v,c,d,m]=[x,x,y,z,0n];
    else if(kind==='A2') [u,v,c,d,m]=[x,y,z,0n,0n];
    else if(kind==='B1') [u,v,c,d,m]=[x,x,y,y,z];
    else [u,v,c,d,m]=[x,y,x-y,0n,z];
    const T2=2n*D-c-d, a=u-c,b=v-d,P=T2-2n*a,Q=T2-2n*b;
    const n=[P,Q,Q,P,T2-2n*u+2n*d-2n*m,2n*(c-d+m),2n*m,Q-2n*m,
             2n*a,2n*u,2n*v,2n*b,2n*u,2n*v,2n*c,2n*d];
    return point(2n*D,n);
  }
  const vertices={
    A1:[[1,0,0,0],[1,1,0,0],[1,1,1,1],[3,2,2,0]],
    A2:[[1,0,0,0],[1,1,0,0],[1,1,1,0],[3,2,0,2],[3,2,2,2]],
    B1:[[1,0,0,0],[1,0,0,1],[1,1,0,0],[1,1,1,0]],
    B2:[[1,0,0,0],[1,0,0,1],[1,1,1,0],[3,2,0,0]]
  };
  const tetra=[['A1',[0,1,3,2]],['A2',[0,1,2,4]],['A2',[0,1,4,3]],
               ['B1',[0,2,3,1]],['B2',[0,3,2,1]]];
  const rings=[[0,1,2,3,5,6],[0,1,2,3,4,7],[8,9,10,11,12,13],[9,10,12,13,14,15]];
  const adjacent=(i,j)=>edges.some(([a,b])=>a===i&&b===j||b===i&&a===j);
  function check(test,reason){if(!test)throw Error(reason)}
  for(let i=0;i<16;i++)for(const cycle of rings)check(cycle.filter(j=>adjacent(i,j)).length===2,'degree witness');
  check(new Set(rings.flat()).size===16,'all rows');
  const rr=[1,0,3,2,5,4,6,8,9,12,11,10,14],cc=[0,1,2,3,4,5,6,8,9,10,11,12,14];
  const minor=rr.map(i=>cc.map(j=>adjacent(i,j)?1n:0n));
  let previous=1n,sign=1n;
  for(let i=0;i<minor.length-1;i++){
    let pivot=i;
    while(pivot<minor.length&&minor[pivot][i]===0n)pivot++;
    check(pivot<minor.length,'singular minor');
    if(pivot!==i){[minor[pivot],minor[i]]=[minor[i],minor[pivot]];sign=-sign}
    const current=minor[i][i];
    for(let j=i+1;j<minor.length;j++)for(let k=i+1;k<minor.length;k++){
      const numerator=current*minor[j][k]-minor[j][i]*minor[i][k];
      check(numerator%previous===0n,'nonintegral determinant');
      minor[j][k]=numerator/previous;
    }
    previous=current;
  }
  check(sign*minor[minor.length-1][minor.length-1]===-4n,'rank certificate');
  const triangleFree=edges.every(([i,j])=>Array.from({length:16},(_,k)=>k).every(k=>!(adjacent(i,k)&&adjacent(j,k))));
  check(triangleFree,'host');
  const splits=new Map(packet.splits.map(([n,p,i,j])=>[n+':'+p,[i,j]]));
  const leaves=new Map(packet.leaves.map(([n,p,...selectors])=>[n+':'+p,selectors]));
  check(splits.size===packet.splits.length&&leaves.size===packet.leaves.length,'duplicated paths');
  const points=new Set(),records=[],byRoot={};
  let biggest=[0n,1n],numControls=0;
  function walk(name,path,corners) {
    const key=name+':'+path;
    if(splits.has(key)){
      const [i,j]=splits.get(key); splits.delete(key);
      check(i>=0&&i<4&&j>=0&&j<4&&i!==j,'split');
      const [a,x]=corners[i],[b,y]=corners[j];
      const h=point(2n*a*b,x.map((t,k)=>t*b+y[k]*a));
      const left=corners.slice(),right=corners.slice();
      left[i]=h; right[j]=h;
      walk(name,path+'0',left); walk(name,path+'1',right); return;
    }
    check(leaves.has(key),'uncovered '+key);
    const ids=leaves.get(key); leaves.delete(key);
    check(ids.length===4,'arity');
    const four=ids.map((id,i)=>{
      check(Number.isInteger(id)&&id>=0&&id<packet.selectors.length,'selector index');
      const [d,...s]=packet.selectors[id].map(BigInt),[b,w]=corners[i];
      check(s.length===16&&d>0n,'dimension');
      check(s.reduce((t,v)=>t+v,0n)===3n*d&&w.reduce((t,v)=>t+v,0n)===6n*b,'mass');
      check(s.every((t,k)=>t>=0n&&t*b<=w[k]*d),'capacity');
      points.add([b,...w].join(','));
      return [d,s];
    });
    for(let i=0;i<4;i++)for(let j=i;j<4;j++){
      const [a,s]=four[i],[b,t]=four[j];
      let n=edges.reduce((v,[x,y])=>v+s[x]*t[y]+s[y]*t[x],0n),d=72n*a*b;
      check(900n*n<=17n*d,'physical mixed-cost bound');
      const h=gcd(n,d); n/=h; d/=h;
      if(n*biggest[1]>biggest[0]*d)biggest=[n,d];
      records.push([name,path,i,j,String(n),String(d)]);numControls++;
    }
    byRoot[name]=(byRoot[name]||0)+1;
  }
  tetra.forEach(([kind,ix],i)=>{
    const name=kind+'-'+i+'-'+i;
    check(packet.regions[i]===name,'root name');
    walk(name,'',ix.map(j=>vector(kind,vertices[kind][j])));
  });
  check(!leaves.size&&!splits.size,'orphan records');
  return {regions:tetra.length,landmark_witnesses:rings.length,regular_plane_lower_rank:13,split_count:packet.splits.length,
          leaf_count:packet.leaves.length,mixed_cost_controls:numControls,distinct_capacities:points.size,
          stored_selectors:packet.selectors.length,leaves_by_root:byRoot,
          max_original_cost:biggest.join('/'),stream:JSON.stringify(records)};
}

if (require.main===module) {
  const fs=require("node:fs");
  const crypto=require("node:crypto");
  const path=require("node:path");
  const file=process.argv[2]||path.join(__dirname,"c6-active-all-chart-policies.json");
  const contents=fs.readFileSync(file,"utf8");
  const hash=bytes=>crypto.createHash("sha256").update(bytes).digest("hex");
  const result=replay(JSON.parse(contents));
  result.control_sha256=hash(result.stream);
  delete result.stream;
  result.payload_sha256=hash(contents);
  console.log(JSON.stringify(result,null,2));
}
