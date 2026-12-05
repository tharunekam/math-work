function replay() {
  let sets=0, starts=0, admissibleArcs=0, wrappingStarts=0;
  for(let m=2;m<=16;m++) for(let mask=1;mask<2**m;mask++) {
    const p=[]; for(let v=0;v<m;v++) if((mask>>v)&1)p.push(v);
    if(p.length<2)continue;
    sets++;
    const gaps=p.map((x,i)=>(m+p[(i+1)%p.length]-x)%m);
    let maximum=0;
    for (let t=0;t<m;t++) {
      starts++;
      let i=0;
      while(i+1<p.length && p[i+1]<=t)i++;
      if(p[0]>t)i=p.length-1;
      const backward=(t+m-p[i])%m;
      const gap=gaps[i];
      let vacant=0;
      while(!((mask>>((t+vacant)%m))&1))vacant++;
      if(!(backward<gap && vacant<gap && (vacant===0||vacant+backward===gap)))throw new Error([m,mask,t]);
      if(t+vacant>=m)wrappingStarts++;
      admissibleArcs+=vacant+1;
      maximum=Math.max(maximum,vacant);
    }
    if(maximum+1!==Math.max(...gaps))throw new Error([m,mask]);
  }
  return {orders:[2,16],sets,starts,admissibleArcs,wrappingStarts};
}
console.log(JSON.stringify(replay(),null,2));
