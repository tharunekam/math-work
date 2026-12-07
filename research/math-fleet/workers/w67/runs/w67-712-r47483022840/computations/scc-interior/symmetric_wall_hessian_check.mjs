function checkSymmetricWallHessian() {
  let state=712621;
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
  let symmetricChecks=0,augmentationChecks=0,pairChecks=0,wallInstances=0,largestInteger=0n;
  for(let instance=0;instance<768;instance++){
    const leftSize=2+random(4),rightSize=2+random(4);
    const count=leftSize+rightSize;
    const vertices=Array.from({length:count},(_,i)=>i);
    const arcs=vertices.map(()=>vertices.map(()=>false));
    for(let i=0;i<leftSize;i++)for(let j=leftSize;j<count;j++){
      const forward=random(2)===1;
      arcs[i][j]=forward;arcs[j][i]=!forward;
    }
    const weights=vertices.map(()=>1+random(5));
    const outgoing=vertices.map(i=>vertices.reduce((sum,j)=>sum+(arcs[i][j]?weights[j]:0),0));
    const threshold=instance%2===0?outgoing[random(count)]:1+random(15);
    const residual=outgoing.map(value=>Math.max(threshold-value,0));
    const active=outgoing.map(value=>value<threshold);
    const wall=outgoing.map(value=>value===threshold);
    if(wall.some(Boolean))wallInstances++;
    const missing=new Set();
    const key=face=>face.join(",");
    for(const quad of combinations(vertices,4)){
      if(quad.filter(i=>i<leftSize).length!==2)continue;
      if(!quad.every(i=>quad.filter(j=>arcs[i][j]).length===1))continue;
      const faces=combinations(quad,3);
      if(!faces.some(face=>missing.has(key(face))))missing.add(key(faces[random(4)]));
    }
    const faces=[...missing].map(face=>face.split(",").map(Number));
    const coefficient=instance%2===0?6:8;
    const direction=vertices.map(()=>random(7)-3);
    const deltaOut=vertices.map(i=>vertices.reduce((sum,j)=>sum+(arcs[i][j]?direction[j]:0),0));
    const scale=128n;
    const objective=(scaledWeights,scaledThreshold)=>{
      let total=0n;
      for(const i of vertices){
        const out=vertices.reduce((sum,j)=>sum+(arcs[i][j]?scaledWeights[j]:0n),0n);
        const deficit=scaledThreshold>out?scaledThreshold-out:0n;
        total+=3n*scaledWeights[i]*deficit*deficit;
      }
      for(const face of faces)total+=BigInt(coefficient)*face.reduce((product,i)=>product*scaledWeights[i],1n);
      return total;
    };
    const base=objective(weights.map(BigInt),BigInt(threshold));
    const plus=objective(weights.map((value,i)=>scale*BigInt(value)+BigInt(direction[i])),scale*BigInt(threshold));
    const minus=objective(weights.map((value,i)=>scale*BigInt(value)-BigInt(direction[i])),scale*BigInt(threshold));
    const symmetric=plus+minus-2n*scale*scale*scale*base;
    let leading=0n,wallCorrection=0n,inactiveAugmentation=0n;
    for(const i of vertices){
      const p=BigInt(weights[i]),z=BigInt(direction[i]),u=BigInt(deltaOut[i]),r=BigInt(residual[i]);
      if(active[i])leading+=6n*p*u*u-12n*z*r*u;
      if(wall[i]){
        leading+=3n*p*u*u;
        wallCorrection+=3n*z*u*(u<0n?-u:u);
      }
      if(outgoing[i]>threshold)inactiveAugmentation+=3n*p*u*u;
    }
    for(const face of faces){
      const [i,j,k]=face;
      leading+=2n*BigInt(coefficient)*BigInt(
        direction[i]*direction[j]*weights[k]+direction[i]*direction[k]*weights[j]+
        direction[j]*direction[k]*weights[i]);
    }
    check(symmetric===scale*leading-wallCorrection,"symmetric second-difference identity");
    symmetricChecks++;
    const matrix=vertices.map(i=>vertices.map(j=>{
      const fullCommon=vertices.reduce((sum,u)=>sum+(arcs[u][i]&&arcs[u][j]?weights[u]:0),0);
      const activeCommon=vertices.reduce((sum,u)=>sum+(active[u]&&arcs[u][i]&&arcs[u][j]?weights[u]:0),0);
      const missingMarginal=i===j?0:faces.reduce((sum,face)=>sum+
        (face.includes(i)&&face.includes(j)?weights[face.find(v=>v!==i&&v!==j)]:0),0);
      return BigInt(3*(fullCommon+activeCommon)-6*(arcs[i][j]?residual[i]:0)-
        6*(arcs[j][i]?residual[j]:0)+coefficient*missingMarginal);
    }));
    let quadratic=0n;
    for(const i of vertices)for(const j of vertices)quadratic+=BigInt(direction[i])*matrix[i][j]*BigInt(direction[j]);
    check(quadratic===leading+inactiveAugmentation,"half-weight Gram augmentation");
    augmentationChecks++;
    for(let i=0;i<count;i++)for(let j=i+1;j<count;j++){
      if((i<leftSize)!==(j<leftSize))continue;
      const fullDist=vertices.reduce((sum,u)=>sum+(arcs[u][i]!==arcs[u][j]?weights[u]:0),0);
      const activeDist=vertices.reduce((sum,u)=>sum+(active[u]&&arcs[u][i]!==arcs[u][j]?weights[u]:0),0);
      const missingMarginal=faces.reduce((sum,face)=>sum+
        (face.includes(i)&&face.includes(j)?weights[face.find(v=>v!==i&&v!==j)]:0),0);
      check(matrix[i][i]+matrix[j][j]-2n*matrix[i][j]===
        BigInt(3*(fullDist+activeDist)-2*coefficient*missingMarginal),"same-part pair direction identity");
      pairChecks++;
    }
    for(const value of [base,plus,minus,symmetric,leading,wallCorrection,quadratic]){
      const magnitude=value<0n?-value:value;if(magnitude>largestInteger)largestInteger=magnitude;
    }
    const encoded=JSON.stringify({leftSize,weights,threshold,direction,arcs,missing:[...missing]})+"\n";
    for(let i=0;i<encoded.length;i++)fingerprint=((fingerprint^BigInt(encoded.charCodeAt(i)))*1099511628211n)&mask64;
  }
  return {
    scope:"Exact symmetric residual-wall Hessian and half-weight Gram augmentation identities",
    integer_instances:768,
    instances_with_residual_walls:wallInstances,
    symmetric_second_difference_checks:symmetricChecks,
    gram_augmentation_checks:augmentationChecks,
    same_part_pair_identity_checks:pairChecks,
    arithmetic:"BigInt throughout objective and quadratic identities",
    largest_checked_integer:largestInteger.toString(),
    instance_fingerprint_fnv1a64:fingerprint.toString(16).padStart(16,"0"),
    local_minimum_examples_assumed:false
  };
}
console.log(JSON.stringify(checkSymmetricWallHessian(), null, 2));
