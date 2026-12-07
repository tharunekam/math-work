export function randomDominoFloorplans(count, randomSeed = 314229) {
  let randomState = randomSeed >>> 0;
  function random() {
    randomState = (Math.imul(1664525, randomState) + 1013904223) >>> 0;
    return (randomState + 1) / 4294967297;
  }
  const dimensions = [[16,20],[18,20],[18,24],[20,24],[20,28],
    [24,28],[24,30],[28,30],[30,32],[32,36]];
  const boards = [];
  const signatures = new Set();
  let attempted = 0;
  let expanded = 0;
  while (boards.length < count && attempted < count * 20) {
    const [width,height] = dimensions[attempted % dimensions.length];
    attempted++;
    const skyline = Array(width).fill(0);
    const tiles = [];
    const multiplicities = new Map();
    let nodes = 0;
    const maximumTiles = 20;
    function search() {
      if (++nodes > 4000) return false;
      let y = height;
      let x = 0;
      for (let column=0; column<width; column++) {
        if (skyline[column] < y) {y=skyline[column]; x=column;}
      }
      if (y === height) return tiles.length >= 9;
      if (tiles.length >= maximumTiles) return false;
      let run = 0;
      while (x+run < width && skyline[x+run] === y) run++;
      const options = [];
      for (let k=1; k<=Math.min(width,height)/2; k++) {
        if ((multiplicities.get(k) ?? 0) >= 3) continue;
        for (const [w,h] of [[k,2*k],[2*k,k]]) {
          if (w<=run && y+h<=height) {
            const score = 2*k*k * Math.pow(random(), 0.8);
            options.push({k,w,h,score});
          }
        }
      }
      options.sort((a,b)=>b.score-a.score);
      for (const {k,w,h} of options) {
        for (let column=x; column<x+w; column++) skyline[column]=y+h;
        tiles.push([k,x,y,w,h]);
        multiplicities.set(k,(multiplicities.get(k) ?? 0)+1);
        if (search()) return true;
        multiplicities.set(k,multiplicities.get(k)-1);
        tiles.pop();
        for (let column=x; column<x+w; column++) skyline[column]=y;
        if (nodes>4000) return false;
      }
      return false;
    }
    if (search()) {
      const signature=JSON.stringify([width,height,tiles]);
      if (!signatures.has(signature)) {
        signatures.add(signature);
        boards.push({w:width,h:height,mask:"random-floorplan-"+(boards.length),
          tiles,sourceAttempt:attempted,searchNodes:nodes});
      }
    }
    expanded += nodes;
  }
  return {seed:randomSeed,attempted,expanded,boards};
}

export function randomSquaredFloorplans(count, randomSeed = 314229) {
  let randomState = randomSeed >>> 0;
  function random() {
    randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
    return (randomState + 1) / 4294967297;
  }
  const dimensionPairs = [[11,12],[12,13],[13,14],[14,15],[15,16],[16,17],
    [17,18],[18,19],[19,20],[20,21],[21,22],[22,23],[23,24],[24,25]];
  const boards = [];
  const signatures = new Set();
  let attempts = 0;
  let nodes = 0;
  while (boards.length < count && attempts < count*80) {
    const [w,h] = dimensionPairs[attempts++ % dimensionPairs.length];
    const heights = Array(w).fill(0);
    const squares = [];
    const used = new Map();
    let visits = 0;
    function visit() {
      if (++visits>3000) return false;
      let y=h,x=0;
      for(let i=0;i<w;i++)if(heights[i]<y){y=heights[i];x=i;}
      if(y===h) return squares.length>=9;
      if(squares.length>=20) return false;
      let run=0;
      while(x+run<w&&heights[x+run]===y)run++;
      const candidates=[];
      for(let k=1;k<=Math.min(run,h-y,Math.ceil(w*0.70));k++) {
        if((used.get(k)??0)<3)candidates.push([k,k*k*random()*(used.has(k)?0.65:1)]);
      }
      candidates.sort((a,b)=>b[1]-a[1]);
      for(const [k] of candidates) {
        heights.fill(y+k,x,x+k);
        squares.push([k,x,y]);
        used.set(k,(used.get(k)??0)+1);
        if(visit())return true;
        used.set(k,used.get(k)-1);
        squares.pop();
        heights.fill(y,x,x+k);
        if(visits>3000)return false;
      }
      return false;
    }
    const found=visit();
    nodes+=visits;
    if(!found)continue;
    const verticalCut=Array.from({length:w-1},(_,i)=>i+1).some(cut=>
      squares.every(([k,x])=>x+k<=cut||x>=cut));
    const horizontalCut=Array.from({length:h-1},(_,i)=>i+1).some(cut=>
      squares.every(([k,,y])=>y+k<=cut||y>=cut));
    if(verticalCut||horizontalCut)continue;
    const signature=JSON.stringify([w,h,squares]);
    if(signatures.has(signature))continue;
    signatures.add(signature);
    boards.push({w,h:2*h,mask:"random-square-floorplan-"+boards.length,
      sourceAttempt:attempts,tiles:squares.map(([k,x,y])=>[k,x,2*y,k,2*k])});
  }
  return {seed:randomSeed,attempts,nodes,boards};
}
