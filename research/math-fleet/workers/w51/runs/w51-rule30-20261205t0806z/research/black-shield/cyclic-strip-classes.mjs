import { phaseComponents } from './five-cycle-range.mjs';

export function cyclicGraph(width, gaps, diagram) {
  const {period, word, phases, vertices, offsets, edges, sizes, component} = phaseComponents(width, gaps, diagram);
  // Internal edges increase the height by one modulo the gcd of circuit
  // lengths. First assign a height along one spanning search tree per SCC,
  // then compute all edge discrepancies, including both exterior choices.
  const height = new Int32Array(vertices).fill(-1);
  const periods = new Uint32Array(sizes.length);
  let internal = 0, crossing = 0;
  function gcd(a,b) {
    while (b) [a,b]=[b,a%b];
    return a;
  }
  for (let root=0; root<vertices; root++) {
    if (height[root]>=0) continue;
    height[root]=0;
    const todo=[root], group=component[root];
    while (todo.length) {
      const v=todo.pop();
      for(let q=0;q<2;q++) {
        const w=edges[2*v+q], next=component[w];
        if(next!==group) {
          if(next>group) throw Error('An edge raises component rank');
          crossing++;
          continue;
        }
        internal++;
        if(height[w]<0) { height[w]=height[v]+1;todo.push(w); }
        periods[group]=gcd(periods[group],Math.abs(height[v]+1-height[w]));
      }
    }
  }
  const outputs=Array.from({length:sizes.length},(_,r)=>new Uint8Array(periods[r]));
  const components=[];
  for(let phase=0;phase<period;phase++) {
    for (const [i,row] of phases[phase].entries()) {
      const v=offsets[phase]+i, r=component[v], g=periods[r];
      if (g) outputs[r][height[v]%g] |= 1 << (word[phase]|(row&1));
    }
  }
  let ambiguous=0,maximumMultiplier=0;
  for(let r=0;r<sizes.length;r++) {
    const g=periods[r]; if(!g)continue;
    if (g%period!==0 || outputs[r].some(y=>y===0)) throw Error('Broken cyclic classes');
    const mixed=outputs[r].reduce((n,y)=>n+Number(y===3),0);
    if(mixed)ambiguous++;
    maximumMultiplier=Math.max(maximumMultiplier,g/period);
    components.push({size:sizes[r],period:g,mixed});
  }
  if(internal+crossing!==2*vertices || components.length===0)throw Error('Incomplete edge or circuit coverage');
  return {width,gaps,period,vertices,internal,crossing,recurrent:components.length,
    ambiguous,maximumMultiplier,components};
}
