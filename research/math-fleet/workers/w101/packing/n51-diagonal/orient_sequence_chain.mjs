/** Extract the two floorplan orders forced by a geometric placement.
 * A horizontal separation puts a pair in the same order in both permutations.
 * A vertical separation puts it in opposite orders. Diagonally separated
 * rectangles force exactly one of the two orders, whichever separation is used.
 * Overlapping pairs impose no ordering. The resulting orders on such inputs
 * are candidates for a repaired layout.
 */
export function geometryOrders(tiles, options = {}) {
  const n=tiles.length, random=options.random ?? (()=>0.5);
  const followers=[0,1].map(()=>tiles.map(()=>[]));
  const indegree=[new Int32Array(n),new Int32Array(n)];
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const a=tiles[i],b=tiles[j], signs=[];
    if(a[1]+a[3]<=b[1])signs.push([-1,-1]);
    if(b[1]+b[3]<=a[1])signs.push([1,1]);
    if(a[2]+a[4]<=b[2])signs.push([-1,1]);
    if(b[2]+b[4]<=a[2])signs.push([1,-1]);
    if(!signs.length)continue;
    for(let d=0;d<2;d++){
      if(!signs.every(pair=>pair[d]===signs[0][d]))continue;
      if((options.release??0)>0 && random()<options.release)continue;
      const [u,v]=signs[0][d]===-1?[i,j]:[j,i];
      followers[d][u].push(v); indegree[d][v]++;
    }
  }
  const orders=[];
  for(let d=0;d<2;d++){
    const tie=tiles.map(t=>t[1]+t[3]/2+(d?-1:1)*(t[2]+t[4]/2)+
      (options.jitter??0)*(2*random()-1));
    const ready=tiles.map((_,j)=>j).filter(j=>indegree[d][j]===0),order=[];
    while(ready.length){
      let at=0;
      for(let i=1;i<ready.length;i++)if(tie[ready[i]]<tie[ready[at]])at=i;
      const [j]=ready.splice(at,1); order.push(j);
      for(const k of followers[d][j])if(--indegree[d][k]===0)ready.push(k);
    }
    if(order.length!==n)return null;
    orders.push(order);
  }
  return orders;
}

/** Decide the feasibility of every orientation on two fixed floorplan orders.
 * Dimensions use k and k+1 for oblongs, k and 2k for dominoes.
 * The lower and upper positions come from longest paths in the two orders.
 */
export function orientByChains(labels, first, second, side, options = {}) {
  const n = labels.length, kind = options.tileKind ?? "oblong";
  if (!["oblong", "domino"].includes(kind) || !Number.isSafeInteger(side) || side < 1 ||
      new Set(labels).size !== n || labels.some(k => !Number.isSafeInteger(k) || k < 1) ||
      [first,second].some(order => order.length !== n || new Set(order).size !== n ||
        order.some(j => !Number.isInteger(j) || j < 0 || j >= n))) {
    throw Error("Invalid labels, dimension, rectangle family or order");
  }
  const long = labels.map(k => kind === "domino" ? 2*k : k+1);
  const rank = new Int32Array(n);
  second.forEach((j,i) => { rank[j] = i; });
  const successors = [0,1].map(() => labels.map(() => []));
  for (let p = 0; p < n; p++) {
    const j = first[p];
    for (let q = p+1; q < n; q++) {
      const k = first[q], axis = rank[j] < rank[k] ? 0 : 1;
      successors[axis][j].push(k);
    }
  }
  function bounds(flags) {
    return [0,1].map(axis => {
      const sizes = labels.map((k,j) => flags[j] === 1-axis ? long[j] : k);
      const before = new Float64Array(n), after = new Float64Array(n);
      let extent = 0;
      for (const j of first) {
        const end = before[j]+sizes[j];
        extent = Math.max(extent,end);
        for (const next of successors[axis][j]) before[next] = Math.max(before[next],end);
      }
      for (let p = n-1; p >= 0; p--) {
        const j = first[p];
        for (const next of successors[axis][j]) after[j] = Math.max(after[j],sizes[next]+after[next]);
      }
      return {sizes,before,after,extent};
    });
  }
  const preference = labels.map((_,j) => options.preferred?.[j] ? 1 : 0);
  const stats = {nodes:0, forced:0, bound_failures:0, completed_preferences:0};
  let limited = false, witness = null;
  function solve(initial) {
    if (++stats.nodes > (options.cap ?? Infinity)) {limited = true; return false;}
    const flags = initial.slice();
    let lower;
    for (;;) {
      lower = bounds(flags);
      if (lower.some(axis => axis.extent > side)) {stats.bound_failures++; return false;}
      let forced = 0;
      for (let j = 0; j < n; j++) {
        if (flags[j] !== -1) continue;
        const denied = lower.map(axis => axis.before[j]+long[j]+axis.after[j] > side);
        if (denied[0] && denied[1]) {stats.bound_failures++; return false;}
        if (denied[0] || denied[1]) {flags[j] = denied[0] ? 0 : 1; forced++;}
      }
      stats.forced += forced;
      if (!forced) break;
    }
    const proposal = flags.map((f,j) => f === -1 ? preference[j] : f);
    const actual = bounds(proposal);
    stats.completed_preferences++;
    if (actual.every(axis => axis.extent <= side)) {
      witness = labels.map((k,j) => [k,actual[0].before[j],actual[1].before[j],
        actual[0].sizes[j],actual[1].sizes[j]]);
      return true;
    }
    const axis = actual[0].extent >= actual[1].extent ? 0 : 1;
    const current = actual[axis];
    let selected = -1, gain = -1;
    for (let j = 0; j < n; j++) {
      if (flags[j] !== -1 || proposal[j] !== 1-axis) continue;
      const end = current.before[j]+current.sizes[j]+current.after[j];
      if (end !== current.extent) continue;
      const slack = side-lower[1-axis].before[j]-long[j]-lower[1-axis].after[j];
      const value = (long[j]-labels[j])/(1+Math.max(slack,0)*0.02);
      if (value > gain) {gain=value; selected=j;}
    }
    if (selected === -1) throw Error("Overlong chain lacks a free long orientation");
    // Both choices are needed for an exact decision. Shortening the observed
    // overlong chain first is a search order and imposes no extra restriction.
    flags[selected] = axis;
    if (solve(flags)) return true;
    if (limited) return false;
    flags[selected] = 1-axis;
    return solve(flags);
  }
  solve(new Int8Array(n).fill(-1));
  return {status:witness ? "WITNESS" : limited ? "UNKNOWN" : "INFEASIBLE", stats, witness};
}
