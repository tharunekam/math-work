import {recoverCoordinates} from './recover-coordinates.mjs';

export function solveBoundaryPair(input, left, right, maxNodes, coordinateLimit=200000) {
  const {width, height, labels} = input, n=labels.length;
  const dx=labels.flatMap(k=>[k,k+1]), dy=labels.flatMap(k=>[k+1,k]);
  const bits=labels.map((_,i)=>1n<<BigInt(i));
  const leftSet=new Set(left.map(code=>code>>1)), rightSet=new Set(right.map(code=>code>>1));
  if(leftSet.size!==left.length || rightSet.size!==right.length ||
     ![left,right].every(group=>group.every(c=>Number.isInteger(c)&&c>=0&&c<2*n&&dx[c]<=width)&&group.reduce((s,c)=>s+dy[c],0)===height))
    throw Error("Invalid boundary inventory");
  for(const c of left) {
    if(dx[c]===width ? !right.includes(c) : rightSet.has(c>>1)) return {status:"incompatible",nodes:0};
  }
  for(const c of right) if(dx[c]===width&&!left.includes(c)) return {status:"incompatible",nodes:0};
  const endings=Array(width+1).fill(0), fixed=Array.from({length:width},()=>[]);
  let pool=(1n<<BigInt(n))-1n;
  for(const c of left) {pool&=~bits[c>>1];endings[dx[c]]+=dy[c];}
  for(const c of right) {
    pool&=~bits[c>>1];
    if(dx[c]<width)fixed[width-dx[c]].push(c);
  }
  const trail=[[0,left.slice()]];
  let nodes=0, projections=0, inconclusive=0, solution=null, cutoff=false;
  function visit(events,available,from) {
    let x=from;
    while(x<width&&!events[x]&&!fixed[x].length)x++;
    if(x===width) {
      if(available!==0n||events[width]!==height)return false;
      projections++;
      const geometry=recoverCoordinates(input,trail,coordinateLimit);
      if(geometry.status==="realized"){
        solution={tiles:geometry.tiles,trail:trail.map(([t,cs])=>[t,cs.slice()])};
        return true;
      }
      if(geometry.status==="deferred")inconclusive++;
      return false;
    }
    if(nodes>=maxNodes){cutoff=true;return true;}
    nodes++;
    const anchors=fixed[x];
    const demand=events[x]-anchors.reduce((s,c)=>s+dy[c],0);
    if(demand<0)return false;
    const widthLeft=width-x;
    const allowed=[],suffix=[];
    for(let i=0;i<n;i++) if((available&bits[i])&&labels[i]<=demand&&labels[i]<widthLeft)allowed.push(i);
    suffix[allowed.length]=1n;
    const keep=(1n<<BigInt(demand+1))-1n;
    for(let j=allowed.length-1;j>=0;j--) {
      const i=allowed[j],old=suffix[j+1];
      let now=old;
      for(const c of [2*i,2*i+1])if(dx[c]<widthLeft&&dy[c]<=demand)now|=old<<BigInt(dy[c]);
      suffix[j]=now&keep;
    }
    const selected=[];
    function choose(j,leftDemand) {
      if(!leftDemand) {
        const group=[...anchors,...selected],next=events.slice();
        let remain=available;
        next[x]=0;
        for(const c of group)next[x+dx[c]]+=dy[c];
        for(const c of selected)remain&=~bits[c>>1];
        trail.push([x,group]);
        const stop=visit(next,remain,x+1);
        trail.pop();
        return stop;
      }
      if(j===allowed.length || !((suffix[j]>>BigInt(leftDemand))&1n))return false;
      const i=allowed[j];
      for(const c of [2*i+1,2*i]) {
        if(dy[c]>leftDemand||dx[c]>=widthLeft)continue;
        selected.push(c);
        const stop=choose(j+1,leftDemand-dy[c]);
        selected.pop();
        if(stop)return true;
      }
      return choose(j+1,leftDemand);
    }
    return choose(0,demand);
  }
  visit(endings,pool,1);
  return {status:solution?"realized":cutoff||inconclusive?"deferred":"excluded",nodes,projections,coordinateDeferrals:inconclusive,solution};
}
