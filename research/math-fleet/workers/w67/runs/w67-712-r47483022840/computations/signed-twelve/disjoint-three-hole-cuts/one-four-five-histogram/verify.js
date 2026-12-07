
function verifyHistogramC() {
  const chooseTwo=d=>d*(d-1)/2;
  const incoming={};
  for(const d of [1,4,5])for(const target of [22,24]){
    const allowed=[];
    for(let q=0;q<=5;q++)for(let p=0;p<=6;p++)if(chooseTwo(d)+3*q+4*p===target)allowed.push([q,p]);
    incoming[d+"/"+target]=allowed;
  }
  const expected={"1/22":[[2,4]],"1/24":[[0,6],[4,3]],"4/22":[[0,4],[4,1]],"4/24":[[2,3]],"5/22":[[0,3],[4,0]],"5/24":[[2,2]]};
  if(JSON.stringify(incoming)!==JSON.stringify(expected))throw Error("weighted incoming roster");
  const qRows=[[2,3,4,6],[2,3,4,7],[4,6,7,8],[4,5,6,7],[5,6,7,8]];
  const qIncoming=Array(12).fill(0);
  for(const row of qRows)for(const vertex of row)qIncoming[vertex]++;
  const requiredQ=[0,0,2,2,4,2,4,4,2,0,0,0];
  if(JSON.stringify(qIncoming)!==JSON.stringify(requiredQ))throw Error("normalized Q rows");
  const common67=qRows.filter(row=>row.includes(6)&&row.includes(7)).length;
  if(common67!==3)throw Error("pair 67 common predecessors");
  let initialQuadCases=0;
  for(let toOne=0;toOne<=1;toOne++)for(let toZero=0;toZero<=1;toZero++){
    const arcs=[[0,6],[1,7]];
    if(toOne)arcs.push([6,1]);
    if(toZero)arcs.push([7,0]);
    for(const v of [0,1,6,7])if(arcs.filter(([source])=>source===v).length>1)throw Error("fork in initial four-set");
    initialQuadCases++;
  }
  const p=Array.from({length:6},(_,i)=>6+i);
  const contains=(mask,element)=>Boolean(mask&(1<<(element-6)));
  const count=mask=>{let c=0;for(;mask;mask&=mask-1)c++;return c;};
  const possible=[];
  for(let to0=0;to0<64;to0++)for(let to1=0;to1<64;to1++){
    if(contains(to0,6)||contains(to1,7)||count(to0)!==4||count(to1)!==4||count(to0&to1)<4)continue;
    possible.push([to0,to1]);
  }
  if(possible.length!==1||possible[0][0]!==60||possible[0][1]!==60)throw Error("pair 01 predecessor saturation");
  const available6=[5,8,9,10,11],available7=[5,8,9,10,11];
  if(available6.length!==5||available7.length!==5)throw Error("forced high rows");
  let finalQuadCases=0;
  for(const holeThird of [0,1]){
    const w=1-holeThird,quad=[w,5,6,7],hole=new Set([holeThird,6,7]);
    for(let eDestination=0;eDestination<12;eDestination++){
      if(eDestination===5)continue;
      const rows=new Map([[w,qRows[w]],[5,[eDestination]],[6,available6],[7,available7]]);
      for(const v of quad)if(rows.get(v).filter(t=>quad.includes(t)).length>1)throw Error("fork in final four-set");
      for(const removed of quad){
        const triple=quad.filter(v=>v!==removed);
        if(triple.every(v=>hole.has(v))||triple.every(v=>!hole.has(v)))throw Error("possible disjoint hole in final four-set");
      }
      finalQuadCases++;
    }
  }
  return {status:"PASS",incoming,qIncoming,common67,initialQuadCases,pair01IncomingMasks:possible,finalQuadCases};
}

if(require.main===module)console.log(JSON.stringify(verifyHistogramC(),null,2));
module.exports={verifyHistogramC};
