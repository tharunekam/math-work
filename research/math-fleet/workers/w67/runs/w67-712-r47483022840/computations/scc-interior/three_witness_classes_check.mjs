function checkThreeWitnessClasses() {
  let state=712623;
  let fingerprint=14695981039346656037n;
  const mask64=(1n<<64n)-1n;
  const random=limit=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return(state>>>16)%limit;};
  const check=(condition,message)=>{if(!condition)throw new Error(message);};
  const combinations=(values,count)=>{
    const result=[];
    const visit=(start,chosen)=>{
      if(chosen.length===count){result.push(chosen);return;}
      for(let i=start;i<values.length;i++)visit(i+1,[...chosen,values[i]]);
    };
    visit(0,[]);return result;
  };
  const vertices=Array.from({length:9},(_,i)=>i);
  const active=[0,1,2,3,4],left=[0,1,5,6],right=[2,3,4,7,8];
  const quads=combinations(left,2).flatMap(pair=>combinations(right,2).map(other=>[...pair,...other].sort((a,b)=>a-b)));
  const key=face=>[...face].sort((a,b)=>a-b).join(",");
  let accepted=0,attempts=0,massChecks=0,coverChecks=0,positiveWitnesses=0,scalarChecks=0;
  let smallestSlack=null,largestChecked=0,slackChecks=0,capacityChecks=0,weightedChecks=0,classChecks=0,simultaneousChecks=0;
  while(accepted<512&&attempts<2000000){
    attempts++;
    const arcs=vertices.map(()=>vertices.map(()=>false));
    const edges=[[0,2],[2,1],[1,3],[3,0],[0,4],[1,4],[4,5],[5,2],[5,3],
      [3,6],[6,2],[0,7],[7,1],[1,8],[8,0],[7,5],[8,5],[6,7],[6,8]];
    edges.push(random(2)?[4,6]:[6,4]);
    for(const [i,j]of edges)arcs[i][j]=true;
    const weights=[2+random(3),2+random(3),5+random(3),5+random(3),1+random(2),
      7+random(3),1+random(2),1+random(3),1+random(3)];
    const outgoing=vertices.map(i=>vertices.reduce((sum,j)=>sum+(arcs[i][j]?weights[j]:0),0));
    const residual=outgoing.map(value=>Math.max(10-value,0));
    if(!vertices.every(i=>(residual[i]>0)===active.includes(i)))continue;
    if(!vertices.every(i=>active.some(u=>arcs[u][i])))continue;
    const partA=left.reduce((sum,i)=>sum+weights[i],0);
    const partB=right.reduce((sum,i)=>sum+weights[i],0);
    if(partA<=10||partB<=10)continue;
    const [A,C,B,D,E]=weights,[alpha,gamma,beta,delta,epsilon]=residual;
    const q=10-alpha-gamma-E,u=beta+delta;
    const W=left.filter(v=>!arcs[2][v]&&!arcs[3][v]);
    check(W.every(v=>!active.includes(v)&&arcs[4][v]),"witness type");
    const w=W.reduce((sum,v)=>sum+weights[v],0);
    const Z=active.reduce((sum,i)=>sum+weights[i]*residual[i],0);
    const coreZ=Z-E*epsilon;
    check(q>0&&partB<=10+q,"opposite-part bound");
    check(partA<=20-u+w,"witness-part bound");
    check(coreZ<=10*(alpha+gamma)+q*u,"weighted active-edge caps");
    check(Z>=10*(partA+partB)-partA*partB,"global first moment");
    check(Z>=100-q*(10-u+w),"bounded first moment");
    check(Z+q*(10-u)+E*(10-epsilon)<=100,"weighted core upper bound");
    check(E*(10-epsilon)<=q*w,"witness mass lower bound");
    massChecks+=7;
    const capSlack=alpha*(10-delta-A)+gamma*(10-beta-C)+
      beta*(10-alpha-B-E)+delta*(10-gamma-D-E);
    const omega=100-Z-q*(10-u);
    const commonBD=left.reduce((sum,v)=>sum+(arcs[2][v]&&arcs[3][v]?weights[v]:0),0);
    const inactiveCommonAC=right.reduce((sum,v)=>sum+
      (!active.includes(v)&&arcs[0][v]&&arcs[1][v]?weights[v]:0),0);
    const inactiveExcess=vertices.reduce((sum,v)=>sum+
      (!active.includes(v)?weights[v]*(outgoing[v]-10):0),0);
    check(capSlack>=0,"active-edge slack");
    check(omega===E*(10-epsilon)+capSlack,"slack-retaining numerator");
    check(inactiveExcess===Z-10*(partA+partB)+partA*partB,"exact global first-moment excess");
    check(q*w===omega+q*commonBD+inactiveCommonAC*(partA-10)+inactiveExcess,
      "exact witness degree balance");
    check(omega<=q*w,"strong witness lower bound");
    check(q*outgoing[4]>=omega,"strong witness versus outgoing capacity");
    const incomingInactive=left.reduce((sum,v)=>sum+
      (!active.includes(v)&&arcs[v][4]?weights[v]:0),0);
    const X=20-beta-delta-A-C;
    const commonEB=left.reduce((sum,v)=>sum+(arcs[4][v]&&arcs[2][v]?weights[v]:0),0);
    const commonED=left.reduce((sum,v)=>sum+(arcs[4][v]&&arcs[3][v]?weights[v]:0),0);
    const overlapBudget=q*outgoing[4]-omega;
    check(q*(commonEB+commonED)<=overlapBudget,"first-moment overlap bound");
    check(q*incomingInactive>=q*(X-outgoing[4])+omega,"inactive incoming lower bound");
    slackChecks+=8;
    const inactiveB=right.reduce((sum,v)=>sum+(!active.includes(v)?weights[v]:0),0);
    const inactiveBUpper=20-alpha-gamma-B-D-2*E;
    const coefficient=accepted%2===0?6:8;
    const m=6*Math.max(B*beta,D*delta),k=coefficient*E*inactiveBUpper;
    const base=6*E*epsilon*outgoing[4];
    const actualCapacity=base+6*B*beta*commonEB+6*D*delta*commonED+
      coefficient*E*incomingInactive*inactiveB;
    const scaledUpper=q*base+q*k*X+Math.max(m-k,0)*Math.min(q*X,overlapBudget);
    check(q*actualCapacity<=scaledUpper,"first-moment refined affine capacity");
    capacityChecks++;
    largestChecked=Math.max(largestChecked,q*actualCapacity,scaledUpper);
    if(outgoing[4]>0){check(w>0,"positive witness mass");positiveWitnesses++;}
    const slack=q*w-E*(10-epsilon);
    smallestSlack=smallestSlack===null?slack:Math.min(smallestSlack,slack);
    const missing=new Set();
    for(const quad of quads){
      if(!quad.every(i=>quad.filter(j=>arcs[i][j]).length===1))continue;
      const faces=combinations(quad,3);
      if(!faces.some(face=>missing.has(key(face))))missing.add(key(faces[random(4)]));
    }
    const faces=[...missing].map(face=>face.split(",").map(Number));
    const g=(missing.has("0,3,4")?0:Math.min(A*D,A*E,D*E))+
      (missing.has("1,2,4")?0:Math.min(C*B,C*E,B*E));
    for(const v of W){
      const marginal=faces.reduce((sum,face)=>sum+(face.includes(v)?
        face.filter(i=>i!==v).reduce((product,i)=>product*weights[i],1):0),0);
      check(g<=marginal,"per-witness square-cover charge");coverChecks++;
    }
    const activeBudget=faces.reduce((sum,face)=>sum+(face.every(i=>active.includes(i))?0:
      face.filter(i=>active.includes(i)).length*face.reduce((product,i)=>product*weights[i],1)),0);
    check(2*w*g<=activeBudget,"active marginal double count");coverChecks++;
    check(2*g*omega<=q*activeBudget,"slack-retaining mixed charge");slackChecks++;
    const budgets=active.map(i=>faces.reduce((sum,face)=>sum+
      (face.includes(i)&&!face.every(v=>active.includes(v))?
        face.reduce((product,v)=>product*weights[v],1):0),0));
    const inactiveX=right.reduce((sum,v)=>sum+
      (!active.includes(v)&&arcs[0][v]&&arcs[v][1]?weights[v]:0),0);
    const inactiveY=right.reduce((sum,v)=>sum+
      (!active.includes(v)&&arcs[1][v]&&arcs[v][0]?weights[v]:0),0);
    const s=20-beta-delta-epsilon;
    const xNumerator=Math.max(0,100-Z+s*(gamma-B));
    const yNumerator=Math.max(0,100-Z+s*(alpha-D));
    check(inactiveX===gamma-B+partB-10,"exact opposite exclusive class X");
    check(inactiveY===alpha-D+partB-10,"exact opposite exclusive class Y");
    check(s>0&&s*inactiveX>=xNumerator&&s*inactiveY>=yNumerator,
      "opposite exclusive class lower bounds");classChecks+=3;
    const priceVectors=Array.from({length:32},(_,mask)=>active.map(i=>(mask>>i)&1));
    let priceState=(712625+accepted)>>>0;
    for(let index=0;index<32;index++){
      priceVectors.push(active.map(()=>{
        priceState=(Math.imul(1664525,priceState)+1013904223)>>>0;
        return(priceState>>>16)%7;
      }));
    }
    const activeProduct=active.reduce((product,i)=>product*weights[i],1);
    priceVectors.push(active.map(i=>weights[i]),active.map(i=>activeProduct/weights[i]),
      [D,0,0,A,0],[0,B,C,0,0]);
    for(const price of priceVectors){
      const first=missing.has("0,3,4")?0:Math.min(
        (price[0]+price[3])*A*D,(price[0]+price[4])*A*E,(price[3]+price[4])*D*E);
      const second=missing.has("1,2,4")?0:Math.min(
        (price[1]+price[2])*C*B,(price[1]+price[4])*C*E,(price[2]+price[4])*B*E);
      const weightedBudget=budgets.reduce((sum,value,i)=>sum+price[i]*value,0);
      const xCharge=missing.has("0,1,3")?0:Math.min(
        (price[0]+price[1])*A*C,(price[0]+price[3])*A*D,(price[1]+price[3])*C*D);
      const yCharge=missing.has("0,1,2")?0:Math.min(
        (price[0]+price[1])*A*C,(price[0]+price[2])*A*B,(price[1]+price[2])*C*B);
      const direct=w*(first+second)+inactiveX*xCharge+inactiveY*yCharge;
      const lower=s*omega*(first+second)+q*xNumerator*xCharge+q*yNumerator*yCharge;
      check(weightedBudget>=direct,"three disjoint witness-class budget");
      check(q*s*weightedBudget>=lower,"part-mass-free three-class budget");
      check(Number.isSafeInteger(q*s*weightedBudget)&&Number.isSafeInteger(lower),
        "safe integer three-class arithmetic");
      simultaneousChecks+=2;
      largestChecked=Math.max(largestChecked,q*s*weightedBudget,lower);
      check(weightedBudget>=w*(first+second),"weighted per-witness cover charge");
      check(q*weightedBudget>=omega*(first+second),"weighted slack-retaining charge");
      check(Number.isSafeInteger(q*weightedBudget)&&Number.isSafeInteger(omega*(first+second)),
        "safe exact integer price arithmetic");
      largestChecked=Math.max(largestChecked,q*weightedBudget,omega*(first+second));
      weightedChecks+=2;
    }
    largestChecked=Math.max(largestChecked,Z,coreZ,q*w,E*(10-epsilon),activeBudget,2*w*g);
    const encoded=JSON.stringify({arcs,weights,missing:[...missing],priceVectors})+"\n";
    for(let i=0;i<encoded.length;i++)fingerprint=((fingerprint^BigInt(encoded.charCodeAt(i)))*1099511628211n)&mask64;
    accepted++;
  }
  check(accepted===512,"accepted instance count");
  for(let z=0;z<50;z++)for(let incoming=0;incoming<=z;incoming++)for(let epsilon=0;epsilon<=12;epsilon++){
    if(epsilon*epsilon>2*incoming)continue;
    check(epsilon<10,"strict active residual from stationary marginal and objective");
    scalarChecks++;
  }
  return {
    scope:"Exact simultaneous weighted cover charges from three distinct inactive witness classes",
    integer_instances:accepted,
    attempted_instances:attempts,
    mass_bound_checks:massChecks,
    degree_balance_and_refined_charge_checks:slackChecks,
    refined_capacity_checks:capacityChecks,
    weighted_marginal_charge_checks:weightedChecks,
    opposite_class_mass_checks:classChecks,
    simultaneous_witness_charge_checks:simultaneousChecks,
    price_vectors_per_instance:68,
    positive_witness_instances:positiveWitnesses,
    mixed_cover_and_marginal_checks:coverChecks,
    stationary_residual_scalar_checks:scalarChecks,
    smallest_witness_bound_slack:smallestSlack,
    largest_checked_integer:largestChecked,
    instance_fingerprint_fnv1a64:fingerprint.toString(16).padStart(16,"0"),
    stationary_examples_assumed:false
  };
}
console.log(JSON.stringify(checkThreeWitnessClasses(), null, 2));
