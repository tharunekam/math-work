
function countBits(mask) {
  let count=0;
  for (;mask;mask&=mask-1) count++;
  return count;
}
function pairsOf(n) {
  const pairs=[];
  for(let mask=0;mask<(1<<n);mask++) if(countBits(mask)===2) pairs.push(mask);
  return pairs;
}
function allHoleFreeRows(n,ordinary) {
  const full=(1<<n)-1;
  const target=n*(n-1)*(n-2)/6-ordinary.length;
  const domains=Array.from({length:n},(_,vertex)=>{
    const conflicts=ordinary.filter(t=>t&(1<<vertex)).map(t=>t^(1<<vertex));
    const result=[];
    for(let mask=0;mask<=full;mask++) {
      if((mask&(1<<vertex))||conflicts.some(p=>(p&mask)===p)) continue;
      const degree=countBits(mask);
      result.push({mask,forks:degree*(degree-1)/2});
    }
    return result;
  });
  const row=Array(n).fill(0),assignments=[];
  let nodes=0;
  function visit(assigned,forks) {
    nodes++;
    if(forks>target) return;
    if(assigned===full) {if(forks===target)assignments.push(row.slice());return;}
    let vertex=-1,choices=null,upper=forks;
    for(let i=0;i<n;i++) {
      if(assigned&(1<<i))continue;
      let blocked=0;
      for(let j=0;j<n;j++)if((assigned&(1<<j))&&(row[j]&(1<<i)))blocked|=1<<j;
      const remaining=domains[i].filter(choice=>!(choice.mask&blocked));
      upper+=Math.max(...remaining.map(choice=>choice.forks));
      if(choices===null||remaining.length<choices.length){vertex=i;choices=remaining;}
    }
    if(upper<target)return;
    for(const choice of choices){row[vertex]=choice.mask;visit(assigned|(1<<vertex),forks+choice.forks);}
    row[vertex]=0;
  }
  visit(0,0);
  return {nodes,assignments};
}
function ordinaryDegrees(n,ordinary) {
  return Array.from({length:n},(_,i)=>ordinary.filter(t=>t&(1<<i)).length);
}
function profileSpecials(delta,baseDegrees,childDegrees) {
  let choices=0;
  for(let special=0;special<8;special++) {
    let vertexPositive=0,vertexNegative=0,vertexBad=false;
    let linkPositive=0,linkNegative=0,linkBad=false;
    for(let j=0;j<8;j++) {
      const vertex=childDegrees[j]-16+(j===special?1:0);
      if(vertex < -1)vertexBad=true;
      if(vertex>0)vertexPositive+=vertex;
      if(vertex<0)vertexNegative-=vertex;
      const link=childDegrees[j]-baseDegrees[j]-3-(j===special?1:0);
      if(delta===1) {
        if(link<0||link>2)linkBad=true;
      } else if(link < -1 || link>2) linkBad=true;
      if(link>0)linkPositive+=link;
      if(link<0)linkNegative-=link;
    }
    if(vertexBad||vertexNegative>1||vertexPositive>2-delta)continue;
    if(linkBad||linkNegative>(delta===0?1:0)||linkPositive>(delta===0?2:3))continue;
    choices|=1<<special;
  }
  return choices;
}
function firstLifts(ordinary,parentIndex) {
  const n=8,full=255,delta=34-ordinary.length,wanted=13+delta;
  if(delta!==0&&delta!==1)throw Error("unexpected parent size");
  const rowResult=allHoleFreeRows(n,ordinary);
  const stats={parentIndex,ordinary:ordinary.length,rowNodes:rowResult.nodes,orientations:rowResult.assignments.length,choices:0,k4Free:0,profileCompatible:0};
  const children=[],pairs=pairsOf(n),allPairs=(1<<pairs.length)-1;
  const inside=new Int32Array(1<<n),degree=ordinaryDegrees(n,ordinary);
  for(let mask=0;mask<=full;mask++) {
    let bits=0;
    for(let p=0;p<pairs.length;p++)if((mask&pairs[p])===pairs[p])bits|=1<<p;
    inside[mask]=bits;
  }
  const vertexPairs=Array.from({length:n},(_,v)=>allPairs^inside[full^(1<<v)]);
  const oldTriangles=ordinary.map(triple=>inside[triple]);
  for(const row of rowResult.assignments) {
    const incomingBits=new Int32Array(1<<n);
    for(let mask=1;mask<=full;mask++){
      const bit=mask&-mask,v=31-Math.clz32(bit);
      incomingBits[mask]=incomingBits[mask^bit]|(inside[row[v]|bit]&vertexPairs[v]);
    }
    for(let incoming=0;incoming<=full;incoming++){
      const allowed=full^incoming;
      for(let outgoing=allowed;;outgoing=(outgoing-1)&allowed) {
        const link=allPairs&~(incomingBits[incoming]|inside[outgoing]);
        if(countBits(link)===wanted) {
          stats.choices++;
          if(!oldTriangles.some(triangle=>(triangle&link)===triangle)){
            stats.k4Free++;
            const nextDegree=degree.map((d,v)=>d+countBits(link&vertexPairs[v]));
            const specials=profileSpecials(delta,degree,nextDegree);
            if(specials) {
              stats.profileCompatible++;
              const child=ordinary.concat(pairs.flatMap((pair,p)=>(link&(1<<p))?[pair|(1<<n)]:[]));
              const childRows=row.map((r,v)=>(incoming&(1<<v))?r|(1<<n):r).concat([outgoing]);
              children.push({parentIndex,ordinary:child,rows:childRows,degrees:nextDegree.concat([wanted]),specials,delta});
            }
          }
        }
        if(outgoing===0)break;
      }
    }
  }
  return {stats,children};
}

module.exports={firstLifts};
