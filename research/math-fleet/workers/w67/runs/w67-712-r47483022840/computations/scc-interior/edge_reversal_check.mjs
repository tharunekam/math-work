function checkEdgeReversal() {
  let state = 712619;
  let fingerprint = 14695981039346656037n;
  const mask64 = (1n << 64n) - 1n;
  const random = limit => {
    state = (Math.imul(1664525, state) + 1013904223) >>> 0;
    return (state >>> 16) % limit;
  };
  const check = (condition, message) => {
    if (!condition) throw new Error(message);
  };
  const combinations = (values, count) => {
    const result = [];
    const visit = (start, chosen) => {
      if (chosen.length === count) {
        result.push(chosen);
        return;
      }
      for (let i = start; i < values.length; i++) visit(i + 1, [...chosen, values[i]]);
    };
    visit(0, []);
    return result;
  };
  const key = face => [...face].sort((a,b)=>a-b).join(",");
  let flips = 0;
  let coverChecks = 0;
  let massChecks = 0;
  let varianceChecks = 0;
  let largestInteger = 0;
  for (let trial = 0; trial < 512; trial++) {
    const leftSize = 2 + trial % 3;
    const rightSize = 2 + Math.floor(trial / 3) % 3;
    const size = leftSize + rightSize;
    const vertices = Array.from({length:size},(_,i)=>i);
    const left = vertices.slice(0,leftSize);
    const right = vertices.slice(leftSize);
    const arcs = vertices.map(()=>vertices.map(()=>false));
    const edges = [];
    for (const i of left) for (const j of right) {
      const edge = random(2) ? [i,j] : [j,i];
      arcs[edge[0]][edge[1]] = true;
      edges.push(edge);
    }
    const weights = vertices.map(()=>1+random(8));
    const outgoing = vertices.map(i=>vertices.reduce((s,j)=>s+(arcs[i][j]?weights[j]:0),0));
    const threshold = 1 + random(19);
    const residuals = outgoing.map(value=>Math.max(threshold-value,0));
    const quads = combinations(vertices,4).filter(quad=>quad.filter(i=>i<leftSize).length===2);
    const square = quad => quad.every(i=>quad.filter(j=>arcs[i][j]).length===1);
    const missing = new Set();
    for (const quad of quads) if (square(quad)) {
      const faces = combinations(quad,3);
      if (!faces.some(face=>missing.has(key(face)))) missing.add(key(faces[random(4)]));
    }
    const oldFaces = [...missing].map(value=>value.split(",").map(Number));
    const mass = faces => faces.reduce((sum,face)=>sum+face.reduce((product,i)=>product*weights[i],1),0);
    const oldMass = mass(oldFaces);
    const encoded = JSON.stringify({edges,weights,threshold,missing:[...missing]})+"\n";
    for (let i=0;i<encoded.length;i++) fingerprint=((fingerprint^BigInt(encoded.charCodeAt(i)))*1099511628211n)&mask64;
    for (const [i,j] of edges) {
      const sourceRepair = vertices.filter(u=>u!==j && arcs[i][u]);
      const targetRepair = vertices.filter(v=>v!==i && arcs[v][j]);
      const marginal = oldFaces.filter(face=>face.includes(i)&&face.includes(j))
        .reduce((sum,face)=>sum+weights[face.find(v=>v!==i&&v!==j)],0);
      const baseFaces = oldFaces.filter(face=>!face.includes(i)||!face.includes(j));
      arcs[i][j]=false;
      arcs[j][i]=true;
      for (const repair of [sourceRepair,targetRepair]) {
        const faces=[...baseFaces,...repair.map(vertex=>[i,j,vertex])];
        const cover=new Set(faces.map(key));
        check(cover.size===faces.length,"repair faces are distinct");
        for(const quad of quads) if(square(quad)) {
          check(combinations(quad,3).some(face=>cover.has(key(face))),"reversal cover");
        }
        const repairMass=repair.reduce((sum,v)=>sum+weights[v],0);
        const difference=mass(faces)-oldMass;
        const expected=weights[i]*weights[j]*(repairMass-marginal);
        check(difference===expected,"exact missing mass change");
        coverChecks++;
        massChecks++;
        largestInteger=Math.max(largestInteger,Math.abs(difference),Math.abs(expected));
      }
      const nextSource=Math.max(threshold-outgoing[i]+weights[j],0);
      const nextTarget=Math.max(threshold-outgoing[j]-weights[i],0);
      const varianceDifference=3*weights[i]*(nextSource*nextSource-residuals[i]*residuals[i])
        +3*weights[j]*(nextTarget*nextTarget-residuals[j]*residuals[j]);
      const upper=weights[i]*weights[j]*(6*(residuals[i]-residuals[j])+3*(weights[i]+weights[j]));
      check(Number.isSafeInteger(varianceDifference)&&Number.isSafeInteger(upper),"exact integer variance arithmetic");
      check(varianceDifference<=upper,"positive-part variance bound");
      varianceChecks++;
      largestInteger=Math.max(largestInteger,Math.abs(varianceDifference),Math.abs(upper));
      arcs[i][j]=true;
      arcs[j][i]=false;
      flips++;
    }
  }
  return {
    scope:"Exact finite diagnostics of orientation reversal, cover repairs and the scalar variance bound",
    integer_instances:512,
    edge_reversals:flips,
    repaired_cover_checks:coverChecks,
    exact_missing_mass_identities:massChecks,
    variance_upper_bounds:varianceChecks,
    largest_checked_integer:largestInteger,
    instance_fingerprint_fnv1a64:fingerprint.toString(16).padStart(16,"0")
  };
}
console.log(JSON.stringify(checkEdgeReversal(), null, 2));
