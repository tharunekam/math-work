"use strict";

// node verify-seven-obstruction.js clean-seven-obstruction.json clean-links-through-six.json
function ensure(value, message) {
  if (!value) throw new Error(message);
}
function same(a,b,message) {
  ensure(JSON.stringify(a) === JSON.stringify(b), message);
}
function subsets(n,k) {
  const out=[];
  function append(p,start) {
    if (p.length===k) { out.push(p); return; }
    for (let i=start;i<n;i++) append([...p,i],i+1);
  }
  append([],0);
  return out;
}
function edgeIndex(a,b) {
  if (a>b) [a,b]=[b,a];
  return b*(b-1)/2+a;
}
function adjacency(mask,a,b) {
  return a!==b && Boolean(mask >> edgeIndex(a,b) & 1);
}
function pairs(n) {
  const out=[];
  for (let b=1;b<n;b++) for (let a=0;a<b;a++) out.push([a,b]);
  return out;
}
function checkTree(clauses,variables,tree) {
  const stats={nodes:0,units:0,splits:0,conflicts:0};
  function go(node,parent) {
    stats.nodes++;
    const held=new Set(parent);
    for (const [ci,l] of node.units) {
      const clause=clauses[ci];
      ensure(clause && clause.includes(l) && !held.has(-l) &&
        clause.every(t=>t===l || held.has(-t)), "invalid refutation unit");
      held.add(l);
      stats.units++;
    }
    if (Object.hasOwn(node,"conflict")) {
      ensure(clauses[node.conflict]?.every(l=>held.has(-l)), "invalid conflict");
      stats.conflicts++;
      return;
    }
    const v=node.split;
    ensure(Number.isInteger(v) && v>0 && v<=variables && !held.has(v) && !held.has(-v),
      "invalid split");
    stats.splits++;
    go(node.yes,new Set([...held,v]));
    go(node.no,new Set([...held,-v]));
  }
  go(tree,new Set());
  same([stats.nodes,stats.splits,stats.conflicts],[3,1,2],"wrong certificate dimensions");
  return stats;
}

function verify(data,census) {
  ensure(data.vertices===7 && data.mask===395391,"wrong seven-vertex graph");
  const expectedEdges=[[0,1],[0,2],[1,2],[0,3],[1,3],[2,3],[0,4],[1,5],[2,6],[3,6]];
  same(data.edges,expectedEdges,"wrong graph edges");
  same(pairs(7).filter(([a,b])=>adjacency(data.mask,a,b)),expectedEdges,"wrong edge mask");
  ensure(data.source_induced_vertices.length===7 &&
    new Set(data.source_induced_vertices).size===7,"wrong source embedding");
  for (const [a,b] of pairs(7)) {
    const x=data.source_induced_vertices[a], y=data.source_induced_vertices[b];
    ensure(Boolean(data.source_graph_masks[x] >> y & 1)===adjacency(data.mask,a,b) &&
      Boolean(data.source_graph_masks[y] >> x & 1)===adjacency(data.mask,a,b),
      "incorrect source induced graph");
  }
  const triples=[];
  for (let c=2;c<7;c++) for (let b=1;b<c;b++) for (let a=0;a<b;a++) triples.push([a,b,c]);
  same(data.triples,triples,"wrong triple enumeration");
  const index=new Map(triples.map((t,i)=>[t.join(","),i]));
  const clauses=[],origins=[],free=[],fixed=Array(triples.length).fill(false);
  triples.forEach(([a,b,c],i)=>{
    const k=Number(adjacency(data.mask,a,b))+Number(adjacency(data.mask,a,c))+
      Number(adjacency(data.mask,b,c));
    if (k===2) free.push(i);
    else {
      fixed[i]=k===1;
      clauses.push([k===1?i+1:-(i+1)]);
      origins.push({pivot_triple:[a,b,c],link_edges:k});
    }
  });
  for (const q of subsets(7,4)) {
    const faces=q.map(v=>index.get(q.filter(w=>w!==v).join(",")));
    for (let rule=-1;rule<4;rule++) {
      clauses.push(faces.map((v,i)=>(rule<0 || rule===i)?-(v+1):v+1));
      origins.push({quartet:q,forbidden_rule:rule});
    }
  }
  same(data.clauses,clauses,"wrong clause list");
  same(data.origins,origins,"wrong clause provenance");
  const refutation=checkTree(clauses,triples.length,data.refutation);
  ensure((1<<free.length)===1024 && data.free_assignments===1024,"wrong free cube");
  const hostQuartets=subsets(8,4);
  let completions=0;
  for (let code=0;code<(1<<free.length);code++) {
    const bits=fixed.slice();
    free.forEach((v,i)=>bits[v]=Boolean(code>>i&1));
    function edge(t) {
      if (t[0]===0) return Number(adjacency(data.mask,t[1]-1,t[2]-1));
      return Number(bits[index.get(t.map(v=>v-1).join(","))]);
    }
    const valid=hostQuartets.every(q=>{
      const weight=q.reduce((s,v)=>s+edge(q.filter(w=>w!==v)),0);
      return weight!==1 && weight!==4;
    });
    if (valid) completions++;
  }
  ensure(completions===0 && data.completions===0,"found a clean completion");
  same(data.deletion_witnesses.map(r=>r.deleted),[0,1,2,3,4,5,6],"incomplete deletion list");
  for (const record of data.deletion_witnesses) {
    const keep=Array.from({length:7},(_,v)=>v).filter(v=>v!==record.deleted);
    same(record.remaining_link_vertices,keep,"wrong deletion embedding");
    const mask=pairs(6).reduce((s,[a,b],i)=>
      s | (Number(adjacency(data.mask,keep[a],keep[b])) << i),0);
    ensure(mask===record.mask,"wrong deletion graph");
    same(record.to_canonical.slice().sort((a,b)=>a-b),[0,1,2,3,4,5],"nonpermutation");
    for (const [a,b] of pairs(6)) {
      ensure(adjacency(mask,a,b)===adjacency(record.canonical_mask,
        record.to_canonical[a],record.to_canonical[b]),"incorrect canonical mapping");
    }
    const known=census.levels[6].records.find(r=>r.mask===record.canonical_mask);
    ensure(known?.completions>0 && known.witness,"missing census witness");
    const expected=known.witness.edges.map(t=>t.map(v=>v===0?0:
      record.to_canonical.indexOf(v-1)+1).sort((a,b)=>a-b).join(",")).sort();
    same(record.witness.edges.map(t=>t.join(",")).sort(),expected,"witness differs from census transport");
    ensure(record.witness.vertices===7 && record.witness.pivot===0,"wrong witness host");
    const edgeSet=new Set();
    for (const t of record.witness.edges) {
      ensure(t.length===3 && t.every(v=>Number.isInteger(v) && v>=0 && v<7) &&
        t[0]<t[1] && t[1]<t[2] && !edgeSet.has(t.join(",")),"malformed witness edge");
      edgeSet.add(t.join(","));
    }
    for (const q of subsets(7,4)) {
      const weight=q.filter(v=>edgeSet.has(q.filter(w=>w!==v).join(","))).length;
      ensure(weight!==1 && weight!==4,"unclean deletion witness");
    }
    for (const [a,b] of pairs(6)) {
      ensure(edgeSet.has([0,a+1,b+1].join(","))===adjacency(mask,a,b),"wrong deletion pivot link");
    }
  }
  return {vertices:7,clauses:clauses.length,variables:triples.length,
    refutation,independent_assignments:1024,completions,deletion_witnesses:7};
}

function main() {
  const fs=require("node:fs"),crypto=require("node:crypto");
  const raw=fs.readFileSync(process.argv[2],"utf8");
  const rawCensus=fs.readFileSync(process.argv[3],"utf8");
  const data=JSON.parse(raw),census=JSON.parse(rawCensus);
  const censusHash=crypto.createHash("sha256").update(rawCensus).digest("hex");
  ensure(censusHash===data.six_vertex_census_sha256 &&
    censusHash==="caec7773c7d9e29b72877b5929be53a9e8c07b5361f565174d5479f4fc070823",
    "wrong bound six-vertex census");
  console.log(JSON.stringify({...verify(data,census),
    sha256:crypto.createHash("sha256").update(raw).digest("hex")},null,2));
}
if (require.main===module) main();
