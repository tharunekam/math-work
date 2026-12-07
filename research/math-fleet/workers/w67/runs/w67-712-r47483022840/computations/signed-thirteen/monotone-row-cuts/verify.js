function verifyMonotoneRowChanges() {
  const n=4,vertices=[0,1,2,3],pairs=[],triples=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)pairs.push([a,b]);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)triples.push((1<<a)|(1<<b)|(1<<c));
  const pop=word=>{let count=0;for(;word;word&=word-1)count++;return count;};
  function data(rows,holes){
    if(rows.some((row,u)=>(row>>u&1)||vertices.some(v=>(row>>v&1)&&(rows[v]>>u&1))))throw Error("opposite or loop");
    let ordinary=0,forks=0;
    for(let t=0;t<triples.length;t++){
      const mask=triples[t],fork=vertices.some(u=>(mask>>u&1)&&pop(rows[u]&mask)>=2);
      if(fork&&holes.includes(mask))throw Error("forked hole");
      if(fork)forks++;
      else if(!holes.includes(mask))ordinary|=1<<t;
    }
    return {ordinary,score:pop(ordinary)-holes.length,forks,arcs:rows.reduce((sum,row)=>sum+pop(row),0)};
  }
  let legal=0,lowHoleChanges=0,lowCentreChanges=0,blankArcChanges=0,emptyRowChanges=0,invalidControls=0;
  for(let word=0;word<729;word++){
    let value=word;const rows=[0,0,0,0];
    for(const [u,v]of pairs){const state=value%3;value=Math.floor(value/3);if(state===1)rows[u]|=1<<v;if(state===2)rows[v]|=1<<u;}
    const nonfork=triples.filter(mask=>!vertices.some(u=>(mask>>u&1)&&pop(rows[u]&mask)>=2));
    for(let choice=0;choice<(1<<nonfork.length);choice++){
      const holes=nonfork.filter((_,h)=>choice>>h&1),before=data(rows,holes);
      if(before.ordinary===15)continue;
      legal++;
      for(const hole of holes){
        const members=vertices.filter(u=>hole>>u&1);
        if(members.every(u=>pop(rows[u])<=1)){
          const changed=rows.slice();for(const u of members)changed[u]=0;
          changed[members[0]]=hole^(1<<members[0]);
          const after=data(changed,holes.filter(h=>h!==hole));
          if(after.ordinary!==before.ordinary||after.score!==before.score+1)throw Error("three-row star identity");
          lowHoleChanges++;
          let rejected=false;try{data(changed,holes);}catch{rejected=true;}
          if(!rejected)throw Error("forked-hole negative control");
          invalidControls++;
        }
        for(const u of members)if(pop(rows[u])<=1&&members.every(v=>v===u||!(rows[v]>>u&1))){
          const changed=rows.slice();changed[u]=hole^(1<<u);
          const after=data(changed,holes.filter(h=>h!==hole));
          if(after.ordinary!==before.ordinary||after.score!==before.score+1)throw Error("single-row star identity");
          lowCentreChanges++;
        }
      }
      for(let u=0;u<n;u++)for(let v=0;v<n;v++)if(u!==v&&!(rows[u]>>v&1)&&!(rows[v]>>u&1)){
        const degree=pop(rows[u]),affected=holes.filter(h=>(h>>u&1)&&(h>>v&1)&&Boolean(h&rows[u]));
        const changed=rows.slice();changed[u]|=1<<v;
        const after=data(changed,holes.filter(h=>!affected.includes(h)));
        if(after.ordinary&~before.ordinary)throw Error("ordinary inclusion");
        if(after.score-before.score!==-degree+2*affected.length)throw Error("arc score change");
        if(5*(after.score-before.score)+affected.length!==-5*degree+11*affected.length)throw Error("tilted arc identity");
        if(4*(after.score-before.score)+affected.length!==-4*degree+9*affected.length)throw Error("local tilted arc identity");
        blankArcChanges++;
        if(degree===0){
          if(after.ordinary!==before.ordinary||after.score!==before.score||after.arcs!==before.arcs+1)throw Error("empty-row arc identity");
          emptyRowChanges++;
        }
      }
    }
  }
  return {orientations:729,legal_hole_assignments:legal,three_low_rows_to_star:lowHoleChanges,
    one_low_row_to_star:lowCentreChanges,blank_arc_additions:blankArcChanges,
    empty_row_arc_additions:emptyRowChanges,forked_hole_negative_controls:invalidControls};
}
console.log(JSON.stringify(verifyMonotoneRowChanges(),null,2));
