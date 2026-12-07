/** Integer oblong floorplans represented by two permutations (sequence pairs). */
function fromCoordinates(tiles) {
  const n = tiles.length;
  const graph = Array.from({length: 2}, () => Array.from({length: n}, () => []));
  function force(order, a, b, forward, backward) {
    if (forward && !backward) graph[order][a].push(b);
    if (!forward && backward) graph[order][b].push(a);
  }
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) {
    const [,x,y,w,h] = tiles[i], [,u,v,p,q] = tiles[j];
    const l = x+w <= u, r = u+p <= x, b = y+h <= v, t = v+q <= y;
    if (!l && !r && !b && !t) throw Error('Input rectangles overlap');
    force(0,i,j,l||b,r||t);
    force(1,i,j,l||t,r||b);
  }
  const orders = graph.map(edges => {
    const incoming = new Uint16Array(n);
    for (const next of edges) for (const j of next) incoming[j]++;
    const queue = [];
    for (let i=0;i<n;i++) if (!incoming[i]) queue.push(i);
    for (let cursor=0;cursor<queue.length;cursor++)
      for (const j of edges[queue[cursor]]) if (--incoming[j]===0) queue.push(j);
    if (queue.length!==n) throw Error('Forced relative-order cycle');
    return queue;
  });
  return {plus: orders[0], minus: orders[1], turn: tiles.map(([k,,,w])=>w===k?0:1)};
}

function evaluate(labels, state, coords=false) {
  const n=labels.length, rank = new Uint16Array(n);
  const right=new Uint32Array(n), top=new Uint32Array(n);
  let width=0,height=0,moment=0;
  const tiles=coords?[]:null;
  for(let i=0;i<n;i++)rank[state.minus[i]]=i;
  for(let i=0;i<n;i++){
    const id=state.plus[i], k=labels[id], w=k+state.turn[id], h=2*k+1-w;
    let x=0,y=0;
    for(let j=0;j<i;j++){
      const previous=state.plus[j];
      if(rank[previous]<rank[id]) x=Math.max(x,right[previous]);
      else y=Math.max(y,top[previous]);
    }
    right[id]=x+w;top[id]=y+h;
    width=Math.max(width,x+w);height=Math.max(height,y+h);
    moment+=x+y;
    if(coords)tiles.push([k,x,y,w,h]);
  }
  return {width,height,moment,...(coords?{tiles}:{})};
}

function copy(state){return {plus:state.plus.slice(),minus:state.minus.slice(),turn:state.turn.slice()};}

function perturb(state, random) {
  const n=state.plus.length, mode=random(),i=Math.floor(random()*n);
  if(mode<.10){state.turn[i]^=1;return;}
  const j= Math.min(n-1,Math.max(0,i+(random()<.5?-1:1)*
    (random()<.7?1:1+Math.floor(Math.pow(random(),2)*(n-1)))));
  const order=mode<.50?state.plus:state.minus;
  if(mode<.82){[order[i],order[j]]=[order[j],order[i]];return;}
  if(mode<.94){order.splice(j,0,order.splice(i,1)[0]);return;}
  const a=order[i],b=order[j];
  for(const x of [state.plus,state.minus]){
    const ai=x.indexOf(a),bi=x.indexOf(b);
    [x[ai],x[bi]]=[x[bi],x[ai]];
  }
}

function searchSequence(labels, side, initial, seed, iterations, warm=null) {
  let r=seed>>>0;
  function random(){r^=r<<13;r^=r>>>17;r^=r<<5;return (r>>>0)/4294967296;}
  let best=copy(warm||initial),value=evaluate(labels,best);
  if(labels.reduce((s,k)=>s+k*(k+1),0)!==side*side)throw Error('Wrong total area');
  // The dominant term counts excess bounding lengths. The remaining terms break
  // equal-length plateaus, first by area, then by the total compacted coordinates.
  function energy(v) {
    const dx=Math.max(0,v.width-side),dy=Math.max(0,v.height-side);
    return dx+dy+.28*Math.max(dx,dy)+.14*(v.width*v.height-side*side)/side+
      .0001*v.moment/labels.length;
  }
  let score=energy(value),current=copy(best),currentScore=score;
  let accepted=0,bestAt=0;
  for(let i=1;i<=iterations && (value.width>side||value.height>side);i++){
    const phase=(i-1)%30000;
    if(phase===0){current=copy(best);currentScore=score;}
    const next=copy(current);perturb(next,random);
    const v=evaluate(labels,next), s=energy(v);
    const temperature=(3+(Math.floor(i/30000)%4)*1.1)*Math.pow(.004,phase/30000);
    if(s<=currentScore||random()<Math.exp((currentScore-s)/temperature)){
      current=next;currentScore=s;accepted++;
    }
    if(s<score){best=next;value=v;score=s;bestAt=i;}
  }
  return {labels,side,seed,iterations,accepted,bestAt,energy:score,
    state:best,...evaluate(labels,best,true)};
}

function replayPartial(partial) {
  const labels=partial.tiles.slice(),tiles=partial.pieces.map(p=>[p.k,p.x,p.y,p.width,p.height]);
  let x=0;
  for(const k of partial.missing){tiles.push([k,x,partial.side,k,k+1]);x+=k;}
  const state=fromCoordinates(tiles),lookup=new Map(labels.map((k,i)=>[k,i]));
  return {plus:state.plus.map(i=>lookup.get(tiles[i][0])),minus:state.minus.map(i=>lookup.get(tiles[i][0])),
    turn:labels.map(k=>state.turn[tiles.findIndex(t=>t[0]===k)])};
}

export {fromCoordinates,evaluate,searchSequence,replayPartial};
