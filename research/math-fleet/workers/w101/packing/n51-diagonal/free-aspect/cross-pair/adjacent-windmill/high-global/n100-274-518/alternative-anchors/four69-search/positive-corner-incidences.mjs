export function forceCornerIncidences(model, assumptions = []) {
  const n = model.count;
  const bits = Array.from({length:n}, (_, node) => 1n << BigInt(node));
  const reach = bits.slice(), strict = Array(n).fill(0n);
  for (const [from, to, positive] of [...model.edges, ...assumptions]) {
    reach[from] |= bits[to];
    if (positive) strict[from] |= bits[to];
  }
  for (let via=0; via<n; via++) for (let from=0; from<n; from++) {
    if (!(reach[from] & bits[via])) continue;
    if (strict[from] & bits[via]) strict[from] |= reach[via];
    strict[from] |= strict[via];
    reach[from] |= reach[via];
  }
  function contradiction() { return strict.some((row, node) => row & bits[node]); }
  const forced = [];
  const derived = [];
  if (contradiction()) return {status:"strict_cycle", forced, derived};
  const implied = ([from,to,positive]) => Boolean((positive ? strict[from] : reach[from]) & bits[to]);
  const possible = ([from,to,positive]) => !((positive ? reach[to] : strict[to]) & bits[from]);
  const equal = (from,to) => Boolean((reach[from] & bits[to]) && (reach[to] & bits[from]));
  function add([first, second, positive]) {
    if (implied([first,second,positive])) return true;
    if (!possible([first,second,positive])) return false;
    derived.push([first,second,positive]);
    const after = reach[second], afterStrict = strict[second];
    for (let before=0; before<n; before++) {
      if (!(reach[before] & bits[first])) continue;
      if (positive || (strict[before] & bits[first])) strict[before] |= after;
      strict[before] |= afterStrict;
      reach[before] |= after;
    }
    return !contradiction();
  }
  while (true) {
    let required=null, split=null;
    for (let tile=0; tile<model.rectangles.length && !required; tile++) {
      const box=model.rectangles[tile];
      for (let face=0; face<4 && !required; face++) {
        const origin=box[face], wall=face%2 ? model.upper : model.lower;
        if (equal(origin,wall)) continue;
        const cross=face<2 ? 2 : 0;
        for (let endpoint=0; endpoint<2; endpoint++) {
          const coordinate=box[cross+endpoint];
          const options=[];
          if (possible([origin,wall,0]) && possible([wall,origin,0])) {
            options.push({neighbor:null,opposite:wall,edges:[[origin,wall,0],[wall,origin,0]]});
          }
          for (const neighbor of model.neighbors[tile][face]) {
            const other=model.rectangles[neighbor], opposite=other[face^1];
            const edges=[[origin,opposite,0],[opposite,origin,0],
              [other[cross],coordinate,endpoint],[coordinate,other[cross+1],1-endpoint]];
            if (edges.every(possible)) options.push({neighbor,opposite,edges});
          }
          if (options.some(option=>option.edges.every(implied))) continue;
          if (!options.length) return {status:"missing_corner_neighbor",tile,face,endpoint,forced,derived};
          const descriptor={tile,face,endpoint,origin};
          if (options.length===1) {
            required={...descriptor,options:1,edges:options[0].edges.filter(edge=>!implied(edge))};
            break;
          }
          if (!equal(origin,options[0].opposite) && options.every(option=>equal(option.opposite,options[0].opposite))) {
            const other=options[0].opposite;
            required={...descriptor,options:options.length,edges:[[origin,other,0],[other,origin,0]].filter(edge=>!implied(edge))};
            break;
          }
          if (!split || options.length<split.options.length) split={...descriptor,options};
        }
      }
    }
    if (!required) return {status:"consistent_corner_incidences",forced,derived,split};
    if (!required.edges.length) throw new Error("nonprogressing forced corner incidence");
    forced.push(required);
    for (const edge of required.edges) {
      if (!add(edge)) return {status:"forced_corner_cycle",forced,derived,edge};
    }
  }
}
