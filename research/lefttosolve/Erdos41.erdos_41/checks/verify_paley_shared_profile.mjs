// Validate the Paley profile directly from ordinary integer B3 sets and their colored triples.
import assert from "node:assert/strict";

function verify(prime) {
  const cells=new Map();
  for(let x=1;x<prime;x++){
    const s=x*x%prime;
    if(!cells.has(s)) cells.set(s,x);
  }
  const sorted=[...cells.keys()].sort((a,b)=>a-b);
  const band=Math.floor(sorted.length/3);
  const m=2*band;
  const colors=[[],[],[]];
  const digits=16*prime+16;
  const pairs=[[0,1],[0,2],[1,2]];
  function encode(x) {
    const [a,b,c]=x.map(v=>v+2*prime);
    return a+digits*(b+digits*c);
  }
  const chosen=sorted.slice(0,3*band);
  for(const [j,s] of chosen.entries()){
    const x=cells.get(s);
    const u=[s*((prime+1)/2)%prime,x,x*x*x%prime];
    const v=[s-u[0],-u[1],-u[2]];
    const [a,b]=pairs[Math.floor(j/band)];
    colors[a].push(encode(u));colors[b].push(encode(v));
  }
  const vertices=colors.flat(), triples=new Set();
  for(let i=0;i<vertices.length;i++) for(let j=i;j<vertices.length;j++)
    for(let k=j;k<vertices.length;k++){
      const s=vertices[i]+vertices[j]+vertices[k];
      assert(!triples.has(s));triples.add(s);
    }
  const colored=new Map();
  for(const a of colors[0]) for(const b of colors[1]) for(const c of colors[2])
    colored.set(a+b+c,[a,b,c]);
  assert.equal(colored.size,m**3);
  let sumAtOne;
  const vertexSet=new Set(vertices);
  for(let t=1;t<prime;t++){
    for(const a of vertices) assert(!vertexSet.has(a+t));
    let shared=0;
    for(const [s,first] of colored){
      const second=colored.get(s+t);
      if(second&&first.some((v,i)=>v===second[i]))shared++;
    }
    let expected=0;
    for(let j=0;j<chosen.length;j++){
      const k=chosen.indexOf(chosen[j]+t);
      if(k>=0&&Math.floor(k/band)===Math.floor(j/band))expected++;
    }
    assert.equal(shared,m*expected);
    assert(expected<=(prime-3)/4);
    assert(expected>=(prime-3)/4-3*t-4);
    if(t===1)sumAtOne=shared;
  }
  return {prime,m,unorderedTriples:triples.size,checkedShifts:prime-1,sharedAtOne:sumAtOne};
}
console.log(JSON.stringify([19,31,43,59,67].map(verify)));
