import fs from "node:fs";
const makeGraph=function(r){const n=r.n,mod=x=>(x%n+n)%n,rot=([a,b,c,d])=>[b,mod(-a),d,mod(-c)],classOf=([a,c])=>[[a,c],[mod(-c),a],[mod(-a),mod(-c)],[c,mod(-a)]].map(z=>z.join()).sort()[0],G=new Map,F=new Set(r.matrices.map(z=>z.join())),done=new Set,edges=[];for(const v of r.matrices){const k=classOf([v[0],v[2]]);if(!G.has(k))G.set(k,[])}for(const v of r.matrices){if(done.has(v.join()))continue;const O=[v,rot(v),rot(rot(v)),rot(rot(rot(v)))];if(!O.every(q=>F.has(q.join())))continue;for(const q of O)done.add(q.join());const u=classOf([v[0],v[2]]),w=classOf([v[1],v[3]]);if(!G.has(w))throw Error("missing vertex");const i=edges.length;G.get(u).push([w,i]);G.get(w).push([u,i]);edges.push([u,w])}const seen=new Set,cc=[];for(const u of G.keys()){if(seen.has(u))continue;const Q=[u],E=new Set;seen.add(u);for(let j=0;j<Q.length;j++)for(const [w,i]of G.get(Q[j])){E.add(i);if(!seen.has(w)){seen.add(w);Q.push(w)}}cc.push({v:Q.length,e:E.size})}return{n,occupied:G.size,doubles:edges.length,loop:edges.filter(([u,w])=>u===w).length,components:cc}};
const files=[
  "odd-terminal-above-24-549-633.jsonl",
  "odd-terminal-above-24-659-729.jsonl",
  "odd-terminal-above-24-733-823.jsonl",
  "odd-terminal-above-24-833-867.jsonl",
  "odd-terminal-above-24-871-973.jsonl",
  "odd-terminal-above-24-981-993.jsonl",
  "projective-compact-343-529-challenge.jsonl",
  "projective-compact-531-1021-challenge-a.jsonl",
  "projective-compact-531-1021-challenge-b.jsonl",
  "terminal-bulk-203-337-challenge.jsonl",
  "terminal-bulk-3-199.jsonl"
];
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const src=new Map(files.flatMap(p=>read("../enumeration/"+p).trim().split("\n").map(s=>JSON.parse(s))).map(z=>[z.n,z]));
const expected=JSON.parse(read("terminal-farey-graph-results.json"));
for(const q of expected.rows){const r=makeGraph(src.get(q.n));if(r.doubles!==q.edges||r.occupied!==q.occupied||r.loop!==q.loops||r.components.length!==q.connected||r.components.some(c=>c.e>c.v)||JSON.stringify(r.components.filter(s=>s.e))!==JSON.stringify(q.components_with_edges))throw Error("modular graph "+q.n);}
console.log("Complete terminal Farey multigraphs passed at 285 levels.");
