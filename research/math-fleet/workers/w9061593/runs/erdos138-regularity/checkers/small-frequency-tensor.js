function runSmallTensorAudit() {
  const p = 3, size = 9;
  const point = (x,y) => ((x%p+p)%p)*p+(y%p+p)%p;
  const x = z => Math.floor(z/p), y = z => z%p;
  const plus = (u,v) => point(x(u)+x(v),y(u)+y(v));
  const lines = [];
  for (let t=0;t<p;t++) {
    lines.push([point(t,0),point(t,1),point(t,2)]);
    lines.push([point(0,t),point(1,t),point(2,t)]);
  }
  const cubes = Array.from({length:size},(_,r)=>Array.from({length:size},(_,h)=>{
    const pts=[r,point(x(r)+x(h),y(r)),point(x(r),y(r)+y(h)),plus(r,h)];
    return {pts,mask:pts.reduce((a,z)=>a|(1<<z),0)};
  }));
  const configurations=[];
  for(let r=0;r<size;r++)for(let g=0;g<size;g++)for(let h=0;h<size;h++) {
    const origins=[r,point(x(r)+x(g),y(r)),point(x(r),y(r)+y(g)),plus(r,g)];
    configurations.push({origins,h,mask:origins.reduce((a,o)=>a|cubes[o][h].mask,0)});
  }
  const sets=Array.from({length:1<<size},(_,mask)=>{
    const complete=configurations.filter(c=>(c.mask&mask)===c.mask);
    const cards=Array.from({length:size},(_,z)=>(mask>>z)&1).reduce((a,b)=>a+b,0);
    if(BigInt(complete.length)*9n**16n < 729n*BigInt(cards)**16n)throw Error("configuration density");
    return {complete, valid:lines.filter(l=>l.every(z=>mask&(1<<z))),
        inputs:cubes.map(row=>row.map(c=>(c.mask&mask)===c.mask))};
  });
  const stats={prime:p,dimension:2,total_domains:sets.length,total_partial_graphs:4**9,admissible_partial_graphs:0,
      cube_configurations_checked:0,anchor_origin_side_hits:0,partial_additivity_checks:0,
      zero_side_checks:0,downward_domain_checks:0,density_inequalities_checked:sets.length};
  for(let state=0;state<4**9;state++) {
    let m=state,mask=0; const val=new Int8Array(size);
    for(let j=0;j<size;j++) {const z=m%4;m=Math.floor(m/4);if(z){mask|=1<<j; val[j]=z-1;}}
    const {complete,valid,inputs}=sets[mask];
    if(valid.some(([a,b,c])=>(val[a]+val[c]+6-2*val[b])%3!==0))continue;
    stats.admissible_partial_graphs++;
    const diff=cubes.map(row=>row.map(({pts:[a,b,c,d]})=>(val[a]-val[b]-val[c]+val[d]+6)%3));
    for(const c of complete) {
      const v=diff[c.origins[0]][c.h];
      if(!c.origins.every(o=>diff[o][c.h]===v))throw Error("cube translation");
    }
    stats.cube_configurations_checked+=complete.length;
    const scores=new Uint16Array(size);
    for(let h=0;h<size;h++) {
      const bins=[0,0,0];
      for(let r=0;r<size;r++)if(inputs[r][h])bins[diff[r][h]]++;
      for(let s=0;s<size;s++)if(inputs[s][h]) {
        scores[s]+=bins[diff[s][h]];
        stats.anchor_origin_side_hits+=bins[diff[s][h]];
      }
    }
    if(Math.max(...scores)*size<complete.length)throw Error("anchor averaging");
    for(let s=0;s<size;s++) {
      for(let h=0;h<size;h++)if(inputs[s][h]) {
        for(const v of [0,point(x(h),0),point(0,y(h)),h]){
          if(!inputs[s][v])throw Error("downward side domain");stats.downward_domain_checks++;
        }
      }
      for(let h=0;h<size;h++)if((x(h)===0||y(h)===0)){
        if(diff[s][h]!==0)throw Error("degenerate side");stats.zero_side_checks++;
      }
      for(const line of lines)for(let a=0;a<p;a++)for(let b=0;b<p;b++) {
        const i=line[a],j=line[b],k=line[(a+b)%p];
        if(inputs[s][i]&&inputs[s][j]&&inputs[s][k]){
          if((diff[s][i]+diff[s][j])%3!==diff[s][k])throw Error("partial side additivity");
          stats.partial_additivity_checks++;
        }
      }
    }
  }
  return stats;
}

console.log(JSON.stringify(runSmallTensorAudit(), null, 2));
