import { readFileSync } from 'node:fs';

function verify(packet) {
  const assert = (ok, why) => { if (!ok) throw Error(why); };
  const tri = n => n*(n-1)/2;
  const upper = 3150, gaps = [];
  const possible = new Set();
  // T(n) - 4n/3 increases for n >= 2. The loss is at most 4n/3.
  for (let n=0; tri(n)-4*n/3<=upper; n++) {
    for (let a=0; 4*a<=n; a++) {
      for (let b=0; 4*a+6*b<=n; b++) possible.add(tri(n)-3*a-8*b);
    }
  }
  for (let q=0; q<=upper; q++) if (!possible.has(q)) gaps.push(q);
  assert(JSON.stringify(gaps)===JSON.stringify(packet.gaps),"gap list");
  const targets = [...new Set(gaps.flatMap(x => [x+1,x+2]))].sort((a,b)=>a-b);
  const remaining = new Set(), wanted = new Set();
  const omit = new Set(packet.omittedTargets||[]);
  const gap = new Set(gaps), key = (c,m) => c+","+m;
  for (const m of targets) for (let c=m+1; c<=upper; c++) {
    if (omit.has(m) || (packet.upperOnly && (c<=10 || c<=2*m))) continue;
    if ([0,1].some(s => gap.has(m-1-s) && possible.has(c-1-s))) continue;
    wanted.add(key(c,m));
    remaining.add(key(c,m));
  }
  const assign = (c,m) => {
    assert(remaining.delete(key(c,m)),"unexpected or repeated assignment "+key(c,m));
  };
  const stats = {gaps:gaps.length,targets:targets.length,cases:wanted.size,small:0,registeredUpper:0,
    twoClassGraphs:0,threeClassGraphs:0,homogeneousPairs:0,occupancies:0,blockPairs:0,blockMasks:0,joinStates:0};
  for (const p of wanted) {
    let [c,m] = p.split(",").map(Number);
    stats.small += c<=10;
    stats.registeredUpper += c>10 && c>2*m;
  }
  function role(mode,v) {
    assert(Number.isInteger(mode) && mode>=0 && mode<=2,"invalid role mode");
    return mode===0 ? 0 : mode===1 ? Number(v>0) : v;
  }
  for (const [c,v,assigned] of packet.homogeneous) {
    const two = v.length===7;
    assert(two || v.length===12,"wrong number of role parameters");
    let a,b,d,ia,ta,ib,tb,ic,tc,ab,ac,bc;
    if (two) { [a,b,ia,ta,ib,tb,ab]=v; d=ic=tc=ac=bc=0; stats.twoClassGraphs++; }
    else { [a,b,d,ia,ta,ib,tb,ic,tc,ab,ac,bc]=v; stats.threeClassGraphs++; }
    assert([a,b,d].every(x=>Number.isInteger(x)&&x>=0)&&a+b+d<=2*c,"anchor sizes");
    const counts=new Set();
    for (let i=0; i<=a; i++) for (let j=0; j<=b; j++) for (let l=0; l<=d; l++) {
      const z=1+role(ia,tri(i))+role(ta,i)+role(ib,tri(j))+role(tb,j)+role(ic,tri(l))+
        role(tc,l)+role(ab,i*j)+role(ac,i*l)+role(bc,j*l);
      stats.occupancies++;
      assert(z<=c && (i!==a||j!==b||l!==d||z===c),"incorrect full homogeneous palette");
      counts.add(z);
    }
    assert(assigned.length>0,"empty assignment");
    for (const m of assigned) { assert(!counts.has(m),"homogeneous witness admits target"); assign(c,m); stats.homogeneousPairs++; }
  }
  // A state records the pair (selected vertices, observed internal colors).
  // Joining states with different tags introduces a separate private color on every cross edge.
  const local = new Map(), radix=4096;
  for (const size of [1,3,4,6,7,8]) {
    const choices = new Set();
    for (let mask=0; mask<(1<<size); mask++) {
      const colors = new Set(), vertices=[];
      for (let i=0; i<size; i++) if ((mask>>i)&1) {
        for (const j of vertices) colors.add(size===3 ? 1 : i^j);
        vertices.push(i);
      }
      choices.add(vertices.length*radix+colors.size);
      stats.blockMasks++;
    }
    local.set(size,[...choices].map(x=>[Math.floor(x/radix),x%radix]));
  }
  for (const [c,m,shift,n,n3,n4,n6,n7,n8] of packet.blocks) {
    const rest=n-3*n3-4*n4-6*n6-7*n7-8*n8;
    assert([rest,n3,n4,n6,n7,n8].every(x=>Number.isInteger(x)&&x>=0)&&tri(n)<radix,"invalid host");
    assert(shift===0||shift===1,"tail marker");
    // Every edge between two singleton vertices is unique.
    let states=new Set(Array.from({length:rest+1},(_,s)=>s*radix+tri(s)));
    for (const [size,count] of [[3,n3],[4,n4],[6,n6],[7,n7],[8,n8]]) for(let j=0; j<count; j++) {
      const next=new Set();
      for (const s of states) {
        const t=Math.floor(s/radix), z=s%radix;
        for(const [u,w] of local.get(size)) next.add((t+u)*radix + z+w+t*u);
      }
      states=next;
      stats.joinStates+=states.size;
    }
    assert(states.has(n*radix+c-1-shift),"incorrect full joined palette");
    for (const s of states) {
      const t=Math.floor(s/radix), z=s%radix;
      assert(1+Number(t>0)*shift+z!==m,"joined witness admits "+key(c,m));
    }
    assign(c,m); stats.blockPairs++;
  }
  assert(remaining.size===0,"uncovered pairs "+[...remaining].slice(0,3));
  assert(stats.gaps===226 && stats.targets===432,"wrong arithmetic spectrum");
  assert(stats.cases===(omit.size?(packet.upperOnly?18228:31046):43828),"wrong case count");
  if (!omit.size) assert(stats.small===13 && stats.registeredUpper===29176,"wrong subdomain");
  return stats;
}

const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const packet=read('packet.json');
for (const [name,mode] of Object.entries(packet.modes)) {
  const result=verify({gaps:packet.gaps,blocks:name==='complete'?packet.blocks:[],
    homogeneous:mode.tables.flatMap(read),omittedTargets:name==='complete'?[]:[...packet.uniformFourTargets,16],
    upperOnly:name==='upper'});
  if (JSON.stringify(result)!==JSON.stringify(mode.expected)) throw Error(name+' receipt mismatch');
  console.log(name,JSON.stringify(result));
}
