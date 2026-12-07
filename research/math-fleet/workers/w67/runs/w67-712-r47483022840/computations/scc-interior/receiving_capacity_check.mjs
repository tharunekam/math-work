function checkReceivingCapacity() {
  let state = 712620;
  let fingerprint = 14695981039346656037n;
  const mask64 = (1n << 64n) - 1n;
  const random = limit => {
    state = (Math.imul(1664525,state)+1013904223)>>>0;
    return (state>>>16)%limit;
  };
  const check = (condition,message) => { if(!condition) throw new Error(message); };
  const combinations = (values,count) => {
    const result=[];
    const visit=(start,chosen)=>{
      if(chosen.length===count){result.push(chosen);return;}
      for(let i=start;i<values.length;i++)visit(i+1,[...chosen,values[i]]);
    };
    visit(0,[]);
    return result;
  };
  const vertices=Array.from({length:9},(_,i)=>i);
  const active=[0,1,2,3,4];
  const left=[0,1,5,6];
  const right=[2,3,4,7,8];
  const quads=combinations(vertices,4).filter(quad=>quad.filter(i=>left.includes(i)).length===2);
  const key=face=>[...face].sort((a,b)=>a-b).join(",");
  let accepted=0;
  let attempts=0;
  let chargeChecks=0;
  let overlapChecks=0;
  let residualChecks=0;
  let capacityChecks=0;
  let largestInteger=0;
  while(accepted<1024 && attempts<100000){
    attempts++;
    const arcs=vertices.map(()=>vertices.map(()=>false));
    const edges=[[0,2],[2,1],[1,3],[3,0],[0,4],[1,4],[4,5],[5,2],[5,3],
      [3,6],[6,2],[0,7],[7,1],[1,8],[8,0],[7,5],[8,5],[6,7],[6,8]];
    edges.push(random(2)?[4,6]:[6,4]);
    for(const [i,j]of edges)arcs[i][j]=true;
    const weights=[2+random(3),2+random(3),5+random(3),5+random(3),1+random(2),
      7+random(3),1+random(2),1+random(3),1+random(3)];
    const outgoing=vertices.map(i=>vertices.reduce((sum,j)=>sum+(arcs[i][j]?weights[j]:0),0));
    const residuals=outgoing.map(value=>Math.max(10-value,0));
    if(!vertices.every(i=>(residuals[i]>0)===active.includes(i)))continue;
    check(vertices.every(i=>active.some(u=>arcs[u][i])),"active domination");
    const missing=new Set();
    for(const quad of quads){
      if(!quad.every(i=>quad.filter(j=>arcs[i][j]).length===1))continue;
      const faces=combinations(quad,3);
      if(!faces.some(face=>missing.has(key(face))))missing.add(key(faces[random(4)]));
    }
    const faces=[...missing].map(face=>face.split(",").map(Number));
    const products=faces.map(face=>face.reduce((product,i)=>product*weights[i],1));
    const activeFaces=faces.map(face=>face.every(i=>active.includes(i)));
    const budgets=active.map(i=>faces.reduce((sum,face,index)=>sum+
      (face.includes(i)&&!activeFaces[index]?products[index]:0),0));
    const totalBudget=budgets.reduce((sum,value)=>sum+value,0);
    const onlyE=faces.map(face=>face.includes(4)&&face.filter(i=>active.includes(i)).length===1);
    const onlyEMass=products.reduce((sum,value,index)=>sum+(onlyE[index]?value:0),0);
    check(onlyEMass>=Math.max(0,2*budgets[4]-totalBudget),"single-active lower budget");
    const outNeighbours=vertices.filter(v=>arcs[4][v]);
    check(outNeighbours.every(v=>!active.includes(v)),"e has no active outneighbour");
    const outCharge=outNeighbours.reduce((sum,v)=>sum+
      faces.reduce((subtotal,face,index)=>subtotal+(face.includes(v)?products[index]:0),0),0);
    const withOut=products.reduce((sum,value,index)=>sum+
      (onlyE[index]&&faces[index].some(v=>outNeighbours.includes(v))?value:0),0);
    const withoutOut=onlyEMass-withOut;
    const incomingInactive=left.filter(v=>!active.includes(v)&&arcs[v][4])
      .reduce((sum,v)=>sum+weights[v],0);
    const inactiveB=right.filter(v=>!active.includes(v)).reduce((sum,v)=>sum+weights[v],0);
    check(withOut<=outCharge,"outneighbour marginal charge");
    check(withoutOut<=weights[4]*incomingInactive*inactiveB,"inactive terminal path capacity");
    chargeChecks+=3;
    const commonEB=vertices.reduce((sum,v)=>sum+(arcs[4][v]&&arcs[2][v]?weights[v]:0),0);
    const commonED=vertices.reduce((sum,v)=>sum+(arcs[4][v]&&arcs[3][v]?weights[v]:0),0);
    const x=outgoing[2]+outgoing[3]-weights[0]-weights[1];
    const partA=left.reduce((sum,v)=>sum+weights[v],0);
    const surplus=outgoing[2]+outgoing[3]+outgoing[4]-partA;
    check(surplus===x-incomingInactive,"overlap surplus decomposition");
    check(commonEB+commonED<=surplus && incomingInactive>=0 && incomingInactive<=x,
      "active domination overlap bound");
    overlapChecks+=2;
    const directResidualCharge=outNeighbours.reduce((sum,v)=>sum+
      weights[v]*active.reduce((inside,u)=>inside+(arcs[u][v]?weights[u]*residuals[u]:0),0),0);
    const reducedResidualCharge=weights[4]*residuals[4]*outgoing[4]+
      weights[2]*residuals[2]*commonEB+weights[3]*residuals[3]*commonED;
    check(directResidualCharge===reducedResidualCharge,"weighted residual double count");
    residualChecks++;
    const inactiveBUpper=20-residuals[0]-residuals[1]-weights[4]-
      weights[2]-weights[3]-weights[4];
    check(inactiveB<=inactiveBUpper,"opposite inactive mass bound");
    const coefficient=accepted%2===0?6:8;
    const actual=6*reducedResidualCharge+coefficient*weights[4]*incomingInactive*inactiveB;
    const upper=6*weights[4]*residuals[4]*outgoing[4]+x*Math.max(
      6*weights[2]*residuals[2],6*weights[3]*residuals[3],
      coefficient*weights[4]*inactiveBUpper);
    check(Number.isSafeInteger(actual)&&Number.isSafeInteger(upper),"exact integer range");
    check(actual<=upper,"eliminated capacity upper bound");
    largestInteger=Math.max(largestInteger,actual,upper,totalBudget,onlyEMass,outCharge);
    capacityChecks+=2;
    const encoded=JSON.stringify({edges,weights,missing:[...missing],coefficient})+"\n";
    for(let i=0;i<encoded.length;i++)fingerprint=((fingerprint^BigInt(encoded.charCodeAt(i)))*1099511628211n)&mask64;
    accepted++;
  }
  check(accepted===1024,"accepted instance count");
  return {
    scope:"Exact combinatorial and algebraic diagnostics for the receiving-both single-active marginal capacity",
    integer_instances:accepted,
    attempted_instances:attempts,
    marginal_and_terminal_path_charge_checks:chargeChecks,
    overlap_identity_and_bound_checks:overlapChecks,
    residual_double_counting_checks:residualChecks,
    inactive_mass_and_capacity_checks:capacityChecks,
    largest_checked_integer:largestInteger,
    instance_fingerprint_fnv1a64:fingerprint.toString(16).padStart(16,"0"),
    stationary_examples_assumed:false
  };
}
console.log(JSON.stringify(checkReceivingCapacity(), null, 2));
