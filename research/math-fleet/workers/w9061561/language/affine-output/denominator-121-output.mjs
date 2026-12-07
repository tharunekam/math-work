// node denominator-121-output.mjs
const period = 22;
const ten = 10n ** 22n;
const cycleDenominator = ten * ten - 1n;
function check(ok, label) { if (!ok) throw new Error(label); }
function word(r) { return (BigInt(r) * (ten-1n) / 121n).toString().padStart(period,"0"); }
function walks(start, digits) {
  let states = [{last:start, emitted:""}];
  for (const ch of digits) {
    const next = [];
    for (const {last, emitted} of states) {
      const distance = Number(ch);
      for (const digit of new Set([last-distance,last+distance])) {
        if (digit >= 0 && digit <= 9) next.push({last:digit, emitted:emitted+String(digit)});
      }
    }
    states = next;
  }
  return states;
}
function graph(r) {
  const digits = word(r);
  const rows = Array.from({length:10}, (_,start)=>walks(start,digits));
  const links = rows.map(row=>row.reduce((t,e)=>{ t[e.last]++; return t; },Array(10).fill(0)));
  const reach = links.map((row,i)=>row.map((count,j)=>Boolean(count)||i===j));
  for(let k=0;k<10;k++) for(let i=0;i<10;i++) for(let j=0;j<10;j++)
    reach[i][j] ||= reach[i][k] && reach[k][j];
  const visited = new Set(), cycles=[];
  for(let i=0;i<10;i++) if(!visited.has(i)) {
    const vertices=[];
    for(let j=0;j<10;j++) if(reach[i][j] && reach[j][i]) {
      vertices.push(j); visited.add(j);
    }
    const edges=vertices.reduce((n,x)=>n+vertices.reduce((m,y)=>m+links[x][y],0),0);
    if(edges) cycles.push({vertices,edges});
  }
  const edges=[];
  for(let i=0;i<10;i++) for(let j=0;j<10;j++) if(links[i][j]) edges.push([i,j,links[i][j]]);
  return {digits,rows,edges,cycles};
}
// Independent technique for the literal fixed-length control, with multiplicity.
function ordinary(digits) {
  let counts = Array(10).fill(1n); counts[0]=0n;
  for (const letter of digits) {
    const jump=Number(letter), next=Array(10).fill(0n);
    for(let i=0;i<10;i++) for(let j=0;j<10;j++)
      if(Math.abs(i-j)===jump) next[j]+=counts[i];
    counts=next;
  }
  return {count:String(counts.reduce((n,m)=>n+m,0n)),
    mask:counts.reduce((n,c,i)=>n+(c ? 2**i : 0),0)};
}
const reps=[];
const seen = new Set();
const residues101 = new Set();
check(cycleDenominator % 101n === 0n && cycleDenominator % 10201n !== 0n, "101 valuation");
for(const rep of [1,2,3,5]) {
  const orbit=[];
  let r=rep;
  while(!orbit.includes(r)) { orbit.push(r); r=10*r%121; }
  check(orbit.length===22 && r===rep, "rotation orbit length");
  let summary;
  for(const r of orbit) {
    check(!seen.has(r), "orbits must be disjoint"); seen.add(r);
    const g=graph(r), next=word(10*r%121);
    check(next===g.digits.slice(1)+g.digits[0], "rotation");
    let cyclicWords=[];
    if(rep===3||rep===5) check(!g.cycles.length, "forbidden period");
    else {
      check(g.cycles.length===1 && g.cycles[0].vertices.length===2 && g.cycles[0].edges===2, "unique cycle");
      const [p,q]=g.cycles[0].vertices;
      const first=g.rows[p].filter(x=>x.last===q), second=g.rows[q].filter(x=>x.last===p);
      check(first.length===1 && second.length===1, "cycle edge multiplicities");
      cyclicWords=[first[0].emitted+second[0].emitted, second[0].emitted+first[0].emitted];
      for(const w of cyclicWords) {
        const residue=Number(BigInt(w)%101n);
        check(residue!==0,"101 pole"); residues101.add(residue);
      }
    }
    if(r===rep) summary={representative:r,word:g.digits,edges:g.edges,cycles:g.cycles,
      emitted:cyclicWords,residues101:cyclicWords.map(w=>Number(BigInt(w)%101n))};
  }
  reps.push(summary);
}
const examples=[];
for(const k of [264,286,880,902]) {
  const n=(2n*10n**BigInt(k)-2n)/11n;
  check(11n*n===2n*10n**BigInt(k)-2n,"integer example index");
  const out=String(n*(n+1n)/2n), result=ordinary(out);
  check(result.mask>0,"ordinary decimal input must exist");
  examples.push({exponent:k, outputLength:out.length, ...result});
}
console.log(JSON.stringify({representatives:reps,orbitsVerified:seen.size,
  residues101:[...residues101].sort((a,b)=>a-b),examples},null,2));
