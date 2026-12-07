export function verifyProjectionTrace(row) {
  const { labels, side, hints, maxExcludedRadius: radius, certificate } = row;
  const sides = Array.isArray(side) ? side : [side,side];
  const n = labels.length;
  const length = (i, r, axis) => labels[i] + (axis === 0 ? r : 1-r);
  const initial = (axis, i, r) => {
    const low = Math.max(0, hints[i][axis+1] - radius);
    const high = Math.min(sides[axis] - length(i,r,axis), hints[i][axis+1] + radius);
    const values = new Set();
    const restriction = row.initialDomains ? BigInt("0x" + row.initialDomains[axis][i][r]) : null;
    for (let v = low; v <= high; v++) {
      if (restriction === null || (restriction & (1n << BigInt(v)))) values.add(v);
    }
    return values;
  };
  const domains = [0,1].map(axis => labels.map((_,i) => [initial(axis,i,0),initial(axis,i,1)]));
  const active = (i,r) => domains[0][i][r].size > 0 && domains[1][i][r].size > 0;
  function lineOptions(axis, line) {
    return labels.map((_,i) => {
      const options = new Set();
      for (let r = 0; r < 2; r++) {
        if (!active(i,r)) continue;
        for (const p of domains[axis][i][r]) {
          options.add(p <= line && line < p+length(i,r,axis) ? length(i,r,1-axis) : 0);
        }
      }
      return [...options];
    });
  }
  function addOptions(previous, choices) {
    const side=previous.length-1;
    const next = new Uint8Array(side+1);
    for (let t=0;t<=side;t++) if(previous[t]) {
      for (const v of choices) if(t+v<=side) next[t+v]=1;
    }
    return next;
  }
  function supportTable(axis, line) {
    const side=sides[1-axis];
    const choices = lineOptions(axis,line);
    const empty = new Uint8Array(side+1);
    empty[0]=1;
    const prefix=[empty], suffix=Array(n+1);
    suffix[n]=empty;
    for(let i=0;i<n;i++)prefix.push(addOptions(prefix[i],choices[i]));
    for(let i=n-1;i>=0;i--)suffix[i]=addOptions(suffix[i+1],choices[i]);
    const supports = choices.map((values,i) => {
      const allowed=new Set();
      for(const v of values) {
        for(let p=0;p+v<=side;p++) if(prefix[i][p] && suffix[i+1][side-v-p]) {
          allowed.add(v);break;
        }
      }
      return allowed;
    });
    return {supports, totalReachable:!!prefix[n][side]};
  }
  function pairSupport(axis,i,r,coordinate,j) {
    if(!domains[1-axis][i][r].size)return false;
    const perpendicular = 1-axis;
    // Enumerate both orientations of j and every candidate start on each axis.
    for(let t=0;t<2;t++) {
      if(!active(j,t))continue;
      for(const start of domains[axis][j][t]) {
        if(coordinate+length(i,r,axis)<=start || start+length(j,t,axis)<=coordinate)return true;
      }
      const atI=domains[perpendicular][i][r];
      const atJ=domains[perpendicular][j][t];
      if(Math.min(...atI)+length(i,r,perpendicular)<=Math.max(...atJ) ||
          Math.min(...atJ)+length(j,t,perpendicular)<=Math.max(...atI))return true;
    }
    return false;
  }
function lineGraph(axis, line) {
    const side=sides[1-axis];
    const edges = Array.from({length:side+1},()=>[]);
    for(let i=0;i<n;i++)for(let r=0;r<2;r++)if(active(i,r)){
      const possible = [...domains[axis][i][r]].some(v=>v<=line && line<v+length(i,r,axis));
      if (!possible) continue;
      for (const start of domains[1-axis][i][r]) {
        edges[start].push({end:start+length(i,r,1-axis),i,r});
      }
    }
    function searchFromStart(omitted) {
      const reachable=new Uint8Array(side+1);
      reachable[0]=1;
      for (let a=0;a<side;a++)if(reachable[a])for(const edge of edges[a]){
        if(edge.i!==omitted)reachable[edge.end]=1;
      }
      return reachable;
    }
    const fromStart=searchFromStart(-1),toEnd=new Uint8Array(side+1);
    toEnd[side]=1;
    for (let a=side-1;a>=0;a--) if(edges[a].some(e=>toEnd[e.end]))toEnd[a]=1;
    const supported=labels.map(()=>[new Set(),new Set()]);
    for(let a=0;a<side;a++)if(fromStart[a])for(const e of edges[a])if(toEnd[e.end])supported[e.i][e.r].add(a);
    const mandatory=new Map();
    function requires(i) {
      if(!mandatory.has(i))mandatory.set(i,!searchFromStart(i)[side]);
      return mandatory.get(i);
    }
    return {feasible:!!fromStart[side],supported,requires};
}
function signedEdgeVerifier(axis,line){
  const target=line===0?sides[1-axis]:line===sides[axis]?-sides[1-axis]:0;
  const choices=labels.map((_,i)=>{
    const terms=new Set();
    for(let r=0;r<2;r++)if(active(i,r)){
      const along=length(i,r,axis),transverse=length(i,r,1-axis);
      for(const v of domains[axis][i][r])terms.add(v===line?transverse:v+along===line?-transverse:0);
    }
    return [...terms];
  });
  const add=(s,terms)=>{const next=new Set();for(const x of s)for(const y of terms)next.add(x+y);return next};
  const left=[new Set([0])],right=Array(n+1);right[n]=new Set([0]);
  for(let i=0;i<n;i++)left.push(add(left[i],choices[i]));
  for(let i=n-1;i>=0;i--)right[i]=add(right[i+1],choices[i]);
  const supports=choices.map((terms,i)=>new Set(terms.filter(c=>{
    for(const x of left[i])if(right[i+1].has(target-c-x))return true;
    return false;
  })));
  return {supports,totalReachable:left[n].has(target)};
}
  let previousLine="",cached=null,removed=0,graphKey="",graphCache=null;
  let oldEdge="",edge=null;
  for(const event of certificate.events) {
    const {axis,i,r,rule}=event;
    const deletedBits=BigInt("0x"+event.removed);
    let mask=0n;
    const deleted=[];
    for (const v of domains[axis][i][r]) if(deletedBits & (1n<<BigInt(v))) {
      mask |= 1n<<BigInt(v);
      deleted.push(v);
    }
    if(mask!==deletedBits || deleted.length===0)throw Error("Invalid domain revision");
    const [kind,param]=rule;
    const key=kind==="strip"?[axis,param].join("/"):"";
    if(key && key!==previousLine)cached=supportTable(axis,param);
    previousLine=key;
    const pathEvent=["mandatoryPathTile","noPathEdge","pathStart"].includes(kind);
    const stripAxis=kind==="pathStart"?param:axis;
    const stripLine=kind==="pathStart"?rule[2]:param;
    const nextGraphKey=pathEvent?[stripAxis,stripLine].join("/"):"";
    if(nextGraphKey && nextGraphKey!==graphKey)graphCache=lineGraph(stripAxis,stripLine);
    graphKey=nextGraphKey;
    const edgeKey=kind==="edgeBalance"?[axis,param].join("/"):"";
    if(edgeKey && edgeKey!==oldEdge)edge=signedEdgeVerifier(axis,param);
    oldEdge=edgeKey;
    for(const v of deleted) {
      if(kind==="strip") {
        const contribution=v<=param && param<v+length(i,r,axis)?length(i,r,1-axis):0;
        if(cached.supports[i].has(contribution))throw Error("Deleted a supported strip contribution");
      } else if(kind==="edgeBalance") {
        const len=length(i,r,axis),weight=length(i,r,1-axis);
        const term=v===param?weight:v+len===param?-weight:0;
        if(edge.supports[i].has(term))throw Error("Deleted a supported signed edge term");
      } else if(kind==="mandatoryPathTile") {
        if(!graphCache.requires(i) || (v<=stripLine && stripLine<v+length(i,r,axis)))throw Error("Unsound required path tile");
      } else if(kind==="noPathEdge") {
        if(graphCache.supported[i][r].size || !(v<=stripLine && stripLine<v+length(i,r,axis)))throw Error("Unsound missing path edge");
      } else if(kind==="pathStart") {
        if(graphCache.supported[i][r].has(v) ||
            [...domains[stripAxis][i][r]].some(p=>!(p<=stripLine && stripLine<p+length(i,r,stripAxis))))throw Error("Unsound transverse start");
      } else if(kind==="nonoverlap") {
        if(pairSupport(axis,i,r,v,param))throw Error("Deleted a supported rectangle origin");
      } else if(kind==="orientation") {
        if(domains[1-axis][i][r].size)throw Error("Deleted an available orientation");
      } else throw Error("Unknown revision");
      domains[axis][i][r].delete(v);removed++;
    }
  }
  for(let a=0;a<2;a++)for(let i=0;i<n;i++)for(let r=0;r<2;r++) {
    let encoded=0n;
    for(const v of domains[a][i][r])encoded |= 1n<<BigInt(v);
    if(encoded.toString(16)!==certificate.domains[a][i][r])throw Error("Final domains differ");
  }
  const fail=certificate.failure;
  if (!fail) {
    if(certificate.status!=="open")throw Error("Missing exclusion reason");
    return {inventory:row.inventory,radius,events:certificate.events.length,removed,reason:"open"};
  }
  if(certificate.status!=="excluded")throw Error("Unexpected status for exclusion");
  if(fail.type==="emptyTile") {
    if(active(fail.i,0)||active(fail.i,1))throw Error("Tile survives");
  } else if(fail.type==="strip") {
    if(supportTable(fail.axis,fail.pos).totalReachable)throw Error("Final line can reach the target");
  } else if(fail.type==="edgeBalance") {
    if(signedEdgeVerifier(fail.axis,fail.pos).totalReachable)throw Error("Final signed balance survives");
  } else if(fail.type==="linePath") {
    if(lineGraph(fail.axis,fail.pos).feasible)throw Error("A full endpoint path survives");
  } else throw Error("Unrecognized exclusion");
  return {inventory:row.inventory,radius,events:certificate.events.length,removed,reason:fail.type};
}

