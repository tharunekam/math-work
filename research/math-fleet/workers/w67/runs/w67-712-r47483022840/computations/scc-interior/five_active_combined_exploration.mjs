function evaluateFiveActive(point,faceMask,options={}) {
  const p=point.slice(0,5),r=point.slice(5,10),K=8;
  const arcs=[[0,2],[2,1],[1,3],[3,0],[0,4],[1,4]];
  const faces=[[0,1,2],[0,1,3],[0,2,3],[1,2,3],[0,3,4],[1,2,4]];
  const side=[0,0,1,1,1];
  const matrix=Array.from({length:5},()=>Array(5).fill(false));
  for(const [i,j] of arcs)matrix[i][j]=true;
  const outgoing=p.map((_,i)=>p.reduce((s,w,j)=>s+(matrix[i][j]?w:0),0));
  const incoming=p.map((_,i)=>p.reduce((s,w,j)=>s+(matrix[j][i]?w:0),0));
  const residualIncoming=p.map((_,i)=>p.reduce((s,w,j)=>s+(matrix[j][i]?w*r[j]:0),0));
  const h=[p[0]+p[1],p[2]+p[3]+p[4]];
  const total=[3-r[2]-r[3]-r[4],2-r[0]-r[1]-p[4]];
  const inactive=[total[0]-h[0],total[1]-h[1]];
  const Z=p.reduce((s,w,i)=>s+w*r[i],0);
  const D2=p.reduce((s,w,i)=>s+w*r[i]*r[i],0);
  const ES=p.reduce((s,w,i)=>s+w*r[i]*outgoing[i],0);
  let activeMissing=0;
  const activeMarginal=Array(5).fill(0);
  const pairMarginal=Array.from({length:5},()=>Array(5).fill(0));
  for(let index=0;index<6;index++){
    if(!(faceMask&(1<<index)))continue;
    const face=faces[index],product=face.reduce((value,i)=>value*p[i],1);
    activeMissing+=product;
    for(const i of face)activeMarginal[i]+=product;
    for(const i of face)for(const j of face)if(i!==j)pairMarginal[i][j]+=p[face.find(v=>v!==i&&v!==j)];
  }
  const J=p.map((w,i)=>6*w*residualIncoming[i]-3*w*r[i]*r[i]-K*activeMarginal[i]);
  const sumJ=J.reduce((s,value)=>s+value,0);
  const singleLower=Math.max(0,2*Math.max(...J)-sumJ);
  const crossLower=(sumJ+singleLower)/2;
  const zeroUpper=2*Z-3*D2-K*activeMissing-crossLower;
  const cuts=[];
  const add=(name,value)=>cuts.push({name,value});
  const maximumZ=options.maximumZ??0.5;
  add("objective",maximumZ-Z);
  add("first_moment",Z-total[0]-total[1]+total[0]*total[1]);
  for(let part=0;part<2;part++){
    add("part_above_one_"+part,total[part]-1);
    add("inactive_mass_"+part,inactive[part]);
    add("side_hessian_diagonal_"+part,3*h[part]-2*Z);
  }
  add("side_hessian_minor",(3*h[0]-2*Z)*(3*h[1]-2*Z)-Z*Z);
  for(let i=0;i<5;i++){
    const opposite=1-side[i],extra=1-r[i]-outgoing[i];
    add("extra_outgoing_lower_"+i,extra);
    add("extra_outgoing_upper_"+i,inactive[opposite]-extra);
    add("marginal_budget_"+i,J[i]/p[i]);
    add("single_deletion_"+i,3*p[i]*p[i]*(total[opposite]-1+r[i])-(1-2*Z));
  }
  add("inactive_missing_mass",zeroUpper);
  add("active_scaling",p.reduce((s,w,i)=>s+w*outgoing[i]*outgoing[i],0)-D2-crossLower/3);
  const inactiveMass=inactive[0]+inactive[1];
  const inactiveTarget=1-Math.pow(Math.max(0,1-inactiveMass),3);
  add("inactive_deletion",3*(inactive[0]*h[1]*h[1]+inactive[1]*h[0]*h[0])+zeroUpper-inactiveTarget);
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
    const oppositeI=1-side[i],oppositeJ=1-side[j];
    const diagonalI=total[oppositeI]-1+r[i]+incoming[i];
    const diagonalJ=total[oppositeJ]-1+r[j]+incoming[j];
    if(side[i]===side[j]){
      const activeCommonIn=p.reduce((s,w,u)=>s+(matrix[u][i]&&matrix[u][j]?w:0),0);
      const activeCommonOut=p.reduce((s,w,u)=>s+(matrix[i][u]&&matrix[j][u]?w:0),0);
      const commonLower=Math.max(0,activeCommonIn,total[oppositeI]-2+r[i]+r[j]+activeCommonOut);
      const entryLower=commonLower+activeCommonIn+(K/3)*pairMarginal[i][j];
      add("half_gram_pair_"+i+j,diagonalI*diagonalJ-entryLower*entryLower);
      add("half_gram_direction_"+i+j,diagonalI+diagonalJ-2*entryLower);
    } else {
      const [source,destination]=matrix[i][j]?[i,j]:[j,i];
      const lower=(K/3)*pairMarginal[i][j];
      const upper=Math.min((2*residualIncoming[i]-r[i]*r[i])/p[j],
        (2*residualIncoming[j]-r[j]*r[j])/p[i]);
      const distance=Math.max(0,lower-2*r[source],2*r[source]-upper);
      add("opposite_pair_interval_"+i+j,upper-lower);
      add("half_gram_opposite_"+i+j,diagonalI*diagonalJ-distance*distance);
      const R1=1-r[source]-p[destination];
      const R2=total[1-side[destination]]-1+r[destination]-p[source];
      const clipped=(3/p[source])*(Math.pow(Math.max(0,r[destination]-p[source]),2)-r[destination]*r[destination]);
      add("reversal_"+i+j,K*Math.min(R1,R2)+6*r[source]+3*p[destination]+clipped-K*pairMarginal[i][j]);
    }
  }
  const g=((faceMask&16)?0:Math.min(p[0]*p[3],p[0]*p[4],p[3]*p[4]))+
    ((faceMask&32)?0:Math.min(p[1]*p[2],p[1]*p[4],p[2]*p[4]));
  add("mixed_square_single",6*r[4]-K*g/p[4]);
  add("mixed_square_charge",(1-r[0]-r[1]-p[4])*sumJ-2*K*p[4]*(1-r[4])*g);
  const X=2-r[2]-r[3]-p[0]-p[1];
  const inactiveBUpper=2-r[0]-r[1]-p[2]-p[3]-2*p[4];
  const capacity=6*p[4]*r[4]*(1-r[4])+X*Math.max(6*p[2]*r[2],6*p[3]*r[3],K*p[4]*inactiveBUpper);
  add("single_active_capacity",capacity-Math.max(0,2*J[4]-sumJ));
  return {cuts,Z,D2,ES,h,total,inactive,J,sumJ,singleLower,zeroUpper,activeMissing,faceMask};
}

function minimizeFivePenalty(evaluate,initial,mask,options={}) {
  const epsilon=options.epsilon??0.002;
  const maximumZ=options.maximumZ??0.4999;
  const iterations=options.iterations??300;
  const project=x=>x.map(value=>Math.min(1-epsilon,Math.max(epsilon,value)));
  const objective=x=>{
    const result=evaluate(x,mask,{maximumZ});
    return result.cuts.reduce((sum,cut)=>sum+Math.pow(Math.min(0,cut.value),2),0);
  };
  const gradient=x=>x.map((_,index)=>{
    const step=1e-6;
    const upper=x.slice(),lower=x.slice();upper[index]+=step;lower[index]-=step;
    return(objective(upper)-objective(lower))/(2*step);
  });
  const identity=()=>Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>+(i===j)));
  const dot=(a,b)=>a.reduce((sum,value,i)=>sum+value*b[i],0);
  let x=project(initial),value=objective(x),g=gradient(x),H=identity(),stepCount=0;
  let best={x:x.slice(),value};
  for(;stepCount<iterations;stepCount++){
    if(value<1e-20)break;
    let direction=g.map((_,i)=>-dot(H[i],g));
    if(dot(direction,g)>=-1e-20){direction=g.map(value=>-value);H=identity();}
    const largest=Math.max(...direction.map(Math.abs));
    if(largest>0.25)direction=direction.map(value=>value*0.25/largest);
    let scale=1,candidate=x,nextValue=value;
    for(let trial=0;trial<25;trial++){
      candidate=project(x.map((value,i)=>value+scale*direction[i]));
      nextValue=objective(candidate);
      if(nextValue<value-1e-15*scale)break;
      scale/=2;
    }
    if(nextValue>=value-1e-16){
      H=identity();direction=g.map((value,i)=>{
        if(x[i]<=epsilon+1e-12&&value>0)return 0;
        if(x[i]>=1-epsilon-1e-12&&value<0)return 0;
        return -value;
      });
      scale=1;
      for(let trial=0;trial<30;trial++){
        candidate=project(x.map((value,i)=>value+scale*direction[i]));
        nextValue=objective(candidate);
        if(nextValue<value-1e-16)break;
        scale/=2;
      }
      if(nextValue>=value-1e-16)break;
    }
    const nextGradient=gradient(candidate);
    const s=candidate.map((value,i)=>value-x[i]),y=nextGradient.map((value,i)=>value-g[i]);
    const sy=dot(s,y);
    if(sy>1e-12){
      const Hy=H.map(row=>dot(row,y)),factor=(1+dot(y,Hy)/sy)/sy;
      H=H.map((row,i)=>row.map((value,j)=>value+factor*s[i]*s[j]-(s[i]*Hy[j]+Hy[i]*s[j])/sy));
    }else H=identity();
    x=candidate;value=nextValue;g=nextGradient;
    if(value<best.value)best={x:x.slice(),value};
  }
  const result=evaluate(best.x,mask,{maximumZ});
  return {faceMask:mask,epsilon,maximumZ,iterations:stepCount,penalty:best.value,
    point:best.x,Z:result.Z,worst:result.cuts.slice().sort((a,b)=>a.value-b.value).slice(0,12)};
}

function runFiveActiveExploration() {
  const initial=[0.5264132543950429,0.8155640605259107,0.08523952340680593,0.2848846077153286,0.04939386773195252,0.41215594536430133,0.17732022772294362,0.1844359394740944,0.41179538213912764,0.005];
  const warm=[0.5570938869835851,0.9322597069689627,0.12788826199607709,0.20902861413050036,0.1166672974431935,0.2856062364030412,0.1714105159576298,0.1083140498282929,0.3634167934058044,0.4487400227401373];
  const swapMask=mask=>((mask&1)<<1)|((mask&2)>>1)|((mask&4)<<1)|((mask&8)>>1)|((mask&16)<<1)|((mask&32)>>1);
  const swapPoint=point=>[point[1],point[0],point[3],point[2],point[4],
    point[6],point[5],point[8],point[7],point[9]];
  const masks=Array.from({length:63},(_,i)=>i+1).filter(mask=>(mask&15)&&mask<=swapMask(mask));
  let randomState=712622;
  const random=()=>{randomState=(Math.imul(randomState,1664525)+1013904223)>>>0;return randomState/4294967296;};
  const representatives=[];
  for(const mask of masks){
    const seeds=[initial,warm,[.55,.8,.15,.25,.15,.3,.2,.17,.4,.4]];
    for(let index=0;index<2;index++)seeds.push(Array.from({length:10},(_,i)=>
      i<2?.4+.5*random():i<5?.05+.25*random():.05+.5*random()));
    let best=null;
    for(const seed of seeds){
      const result=minimizeFivePenalty(evaluateFiveActive,seed,mask,
        {iterations:500,maximumZ:.4999,epsilon:.002});
      if(!best||result.penalty<best.penalty)best=result;
    }
    representatives.push(best);
  }
  const families=[];
  for(let mask=1;mask<64;mask++){
    if(!(mask&15))continue;
    const representativeMask=Math.min(mask,swapMask(mask));
    const representative=representatives.find(result=>result.faceMask===representativeMask);
    const transported=mask!==representativeMask;
    const point=transported?swapPoint(representative.point):representative.point.slice();
    const evaluation=evaluateFiveActive(point,mask,{maximumZ:.4999});
    const penalty=evaluation.cuts.reduce((sum,cut)=>sum+Math.pow(Math.min(0,cut.value),2),0);
    if(Math.abs(penalty-representative.penalty)>1e-10)throw new Error("Symmetry transport mismatch");
    families.push({faceMask:mask,representativeMask,transported,point,penalty,Z:evaluation.Z,
      minimumConstraint:Math.min(...evaluation.cuts.map(cut=>cut.value)),
      worst:evaluation.cuts.slice().sort((a,b)=>a.value-b.value).slice(0,12)});
  }
  return {
    status:"CONJECTURAL_NUMERICAL_EXPLORATION",
    certified_exclusions:0,
    pattern:"Receiving-both five-active bipartite pattern",
    coefficient:8,
    complete_active_face_families:families.length,
    swap_symmetry_representatives:representatives.length,
    deterministic_starts_per_representative:5,
    maximum_iterations_per_start:500,
    search_coordinate_interval:[.002,.998],
    objective_constraint:"Z <= 0.4999",
    penalty_definition:"Sum of squared negative constraint values",
    minimum_observed_penalty:Math.min(...families.map(result=>result.penalty)),
    families,
    representatives
  };
}
console.log(JSON.stringify(runFiveActiveExploration(), null, 2));
