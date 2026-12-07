function checkSamePartMerging() {
  let state=712624;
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
  let missingChecks=0,directionalChecks=0,combinedChecks=0,instancesWithWalls=0,largestChecked=0n;
  for(let instance=0;instance<512;instance++){
    const leftSize=2+random(4),rightSize=2+random(4),count=leftSize+rightSize;
    const vertices=Array.from({length:count},(_,i)=>i);
    const arcs=vertices.map(()=>vertices.map(()=>false));
    for(let i=0;i<leftSize;i++)for(let j=leftSize;j<count;j++){
      const forward=!!random(2);arcs[i][j]=forward;arcs[j][i]=!forward;
    }
    const weights=vertices.map(()=>1+random(6));
    const outgoing=vertices.map(i=>vertices.reduce((sum,j)=>sum+(arcs[i][j]?weights[j]:0),0));
    const threshold=instance%2===0?outgoing[random(count)]:1+random(18);
    const residual=outgoing.map(value=>Math.max(threshold-value,0));
    const active=outgoing.map(value=>value<threshold);
    if(outgoing.includes(threshold))instancesWithWalls++;
    const missing=new Set(),key=face=>face.join(",");
    for(const quad of combinations(vertices,4)){
      if(quad.filter(i=>i<leftSize).length!==2)continue;
      if(!quad.every(i=>quad.filter(j=>arcs[i][j]).length===1))continue;
      const faces=combinations(quad,3);
      if(!faces.some(face=>missing.has(key(face))))missing.add(key(faces[random(4)]));
    }
    const faces=[...missing].map(face=>face.split(",").map(Number));
    const coefficient=instance%2===0?6:8;
    const missingMass=values=>faces.reduce((sum,face)=>sum+
      face.reduce((product,i)=>product*BigInt(values[i]),1n),0n);
    const objective=values=>{
      let total=BigInt(coefficient)*missingMass(values);
      for(const i of vertices){
        const out=vertices.reduce((sum,j)=>sum+(arcs[i][j]?values[j]:0),0);
        const r=Math.max(threshold-out,0);
        total+=3n*BigInt(values[i])*BigInt(r)*BigInt(r);
      }
      return total;
    };
    const mass=missingMass(weights),value=objective(weights);
    const marginals=vertices.map(i=>faces.reduce((sum,face)=>sum+
      (face.includes(i)?face.filter(j=>j!==i).reduce((product,j)=>product*weights[j],1):0),0));
    const gradient=vertices.map(i=>3*residual[i]*residual[i]-
      6*vertices.reduce((sum,v)=>sum+(arcs[v][i]?weights[v]*residual[v]:0),0)+coefficient*marginals[i]);
    for(let i=0;i<count;i++)for(let j=i+1;j<count;j++){
      if((i<leftSize)!==(j<leftSize))continue;
      const pairMarginal=faces.reduce((sum,face)=>sum+
        (face.includes(i)&&face.includes(j)?weights[face.find(v=>v!==i&&v!==j)]:0),0);
      const fullDist=vertices.reduce((sum,v)=>sum+(arcs[v][i]!==arcs[v][j]?weights[v]:0),0);
      const activeDist=vertices.reduce((sum,v)=>sum+
        (active[v]&&arcs[v][i]!==arcs[v][j]?weights[v]:0),0);
      const adjusted=[];
      for(const [destination,source]of [[i,j],[j,i]]){
        const merged=weights.slice();merged[destination]+=merged[source];merged[source]=0;
        const moved=weights[source];
        const expectedMassChange=BigInt(moved*(marginals[destination]-marginals[source])-
          moved*moved*pairMarginal);
        check(missingMass(merged)-mass===expectedMassChange,"exact merged missing mass");
        missingChecks++;
        const inactiveLoss=vertices.reduce((sum,v)=>sum+
          (!active[v]&&arcs[v][source]&&arcs[destination][v]?weights[v]:0),0);
        const delta=objective(merged)-value;
        const linear=BigInt(moved*(gradient[destination]-gradient[source]));
        const remainder=delta-linear;
        const upper=BigInt(moved*moved*(3*(activeDist+inactiveLoss)-coefficient*pairMarginal));
        check(remainder<=upper,"directional stationary-adjusted merging bound");
        directionalChecks++;
        adjusted.push(remainder);
        for(const entry of [mass,value,delta,linear,remainder,upper]){
          const magnitude=entry<0n?-entry:entry;if(magnitude>largestChecked)largestChecked=magnitude;
        }
      }
      const firstWeight=BigInt(weights[i]*weights[i]),secondWeight=BigInt(weights[j]*weights[j]);
      const left=firstWeight*adjusted[0]+secondWeight*adjusted[1];
      const right=firstWeight*secondWeight*BigInt(3*(fullDist+activeDist)-2*coefficient*pairMarginal);
      check(left<=right,"combined quantitative half-Gram bound");
      for(const entry of [left,right]){
        const magnitude=entry<0n?-entry:entry;if(magnitude>largestChecked)largestChecked=magnitude;
      }
      combinedChecks++;
    }
    const encoded=JSON.stringify({leftSize,arcs,weights,threshold,missing:[...missing],coefficient})+"\n";
    for(let i=0;i<encoded.length;i++)fingerprint=((fingerprint^BigInt(encoded.charCodeAt(i)))*1099511628211n)&mask64;
  }
  return {
    scope:"Exact missing-mass changes and stationary-adjusted same-part merging bounds",
    integer_instances:512,
    instances_with_residual_walls:instancesWithWalls,
    exact_missing_mass_changes:missingChecks,
    directional_objective_bounds:directionalChecks,
    combined_pair_bounds:combinedChecks,
    arithmetic:"BigInt for objective, missing mass and final inequalities",
    largest_checked_integer:largestChecked.toString(),
    instance_fingerprint_fnv1a64:fingerprint.toString(16).padStart(16,"0"),
    stationary_examples_assumed:false,
    support_minimal_examples_assumed:false
  };
}
console.log(JSON.stringify(checkSamePartMerging(), null, 2));
