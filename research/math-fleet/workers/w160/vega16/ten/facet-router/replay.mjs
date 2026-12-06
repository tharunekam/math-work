import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";

const read = path => readFileSync(new URL(path, import.meta.url));
const bindings = JSON.parse(read("./bindings.json"));

function boundJson(relativePath, expected) {
  const bytes = read(relativePath);
  assert.equal(bytes.length, expected.bytes);
  assert.equal(createHash("sha256").update(bytes).digest("hex"), expected.sha256);
  assert.equal(createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex"), expected.git_blob);
  return JSON.parse(bytes);
}

function verifyRouter(poly,tri,states,tree){
 const pin=(b,s)=>{if(!b)throw Error(s);},V=poly.vertices,F=poly.constraints,SC=BigInt(poly.scale),dot=(a,b)=>a.reduce((v,x,i)=>v+BigInt(x)*BigInt(b[i]),0n),FV=F.map(f=>V.map(v=>dot(f,v))),gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){let z=a%b;a=b;b=z;}return a;};
 function rank(vectors){const piv=[];for(const row of vectors){let r=row.map(BigInt);for(const [j,v]of piv)if(r[j]!==0n){const b=r[j],a=v[j];r=r.map((z,i)=>z*a-v[i]*b);const g=r.reduce(gcd,0n);if(g>1n)r=r.map(x=>x/g);}const k=r.findIndex(x=>x!==0n);if(k>=0)piv.push([k,r]);}return piv.length;}
 const target = poly.graphs.find(graph => graph.key === 735071281600);
 pin(poly.target === 735071281600 && target && target.edges.length === 17, "donor graph identity");
 const independent = mask => target.edges.every(([i,j]) => !((mask & (1 << i)) && (mask & (1 << j))));
 const maximal = [];
 for (let mask=0; mask<1024; mask++) {
   if (independent(mask) && V[0].every((_,i) => (mask & (1 << i)) || !independent(mask | (1 << i)))) maximal.push(mask);
 }
 pin(maximal.length === 14 && F.slice(10).every((row,j) => row.every((x,i) => x === ((maximal[j] & (1 << i)) ? -3 : 2))), "fourteen maximal independent-set inequalities");
 pin(V.length===78&&F.length===24&&SC===60n,"geometry dimensions");
 for(let i=0;i<10;i++)pin(F[i].length===10&&F[i].every((v,j)=>v===Number(i===j)),"the ten coordinate inequalities");
 for(let [i,v]of V.entries()){pin(v.length===10&&v.every(Number.isSafeInteger)&&v.reduce((s,x)=>s+BigInt(x),0n)===SC,"normalized vertex");pin(FV.every(row=>row[i]>=0n),"infeasible vertex");}
 const dict=new Map(),covered=[],counts={states:0,nonterminal_certified_factors:0,weighted_terms:0,vertex_row_equalities:0,coning_nodes:0,full_simplices:0,possible_active_row_routes:0};
 for(const q of states){pin(q.id===counts.states++&&!dict.has(q.vertices.join(",")),"face ordering");dict.set(q.vertices.join(","),q);const n=q.basis.length;pin(q.basis.every(i=>q.vertices.includes(i))&&rank(q.basis.map(i=>V[i]))===n&&rank(q.vertices.map(i=>V[i]))===n,"face span");
 if(n<=1)continue;
 pin(Object.keys(q.factors).length===F.length,"complete row factor catalogue");for(let r=0;r<F.length;r++){const factor=q.factors[r];counts.nonterminal_certified_factors++;let D=1n,terms=[];
 if(factor.length){D=BigInt(factor[0]);terms=factor[1].map(([j,s])=>[j,BigInt(s)]);pin(D>0n&&terms.length&&terms.every(([j,n])=>q.facets.includes(j)&&n>0n),"positive factors");}
 counts.weighted_terms+=terms.length;for(let v of q.vertices){pin(D*FV[r][v]===terms.reduce((s,[g,w])=>s+w*FV[g][v],0n),"original face inequality factor");counts.vertex_row_equalities++;}}
 }
 function visit(node,ids,used,anc){counts.coning_nodes++;const st=dict.get(ids.join(","));pin(st&&st.basis.length===10-used.length,"face dimensions");pin(rank(anc.map(r=>F[r]))===anc.length&&st.basis.every(v=>anc.every(r=>FV[r][v]===0n)),"the basis spans the real nullspace of the active rows");const a=node.v;pin(ids.includes(a)&&!used.includes(a),"cone vertex");if(node.root!==undefined){pin(ids.length===1&&used.length===9&&Number.isSafeInteger(node.root),"terminal");const target=[...used,a].sort((a,b)=>a-b);pin(JSON.stringify(target)===JSON.stringify(tri.simplices[node.root]),"literal complete simplex");covered.push(node.root);counts.full_simplices++;return;}
 pin(st.basis.length>1&&Object.keys(node.children).length>0,"valid proper cone");for(let r=0;r<F.length;r++){if(FV[r][a]===0n)continue;const factor=st.factors[r];pin(factor.length,"positive row factor");const g=factor[1].find(([g])=>FV[g][a]>0n&&Object.hasOwn(node.children,g));pin(g!==undefined,"no outgoing certified facet for the minimizing inequality");counts.possible_active_row_routes++;}
 for(const [g,t]of Object.entries(node.children)){const r=Number(g);pin(FV[r][a]>0n,"facet misses apex");visit(t,ids.filter(v=>FV[r][v]===0n),[...used,a],[...anc,r]);}
 }
 visit(tree,V.map((_,i)=>i),[],[]);pin(covered.length===tri.simplices.length&&new Set(covered).size===tri.simplices.length&&covered.every(k=>k>=0&&k<tri.simplices.length),"complete list");return counts;}

function testRationalRoutes(poly,tri,faces,tree) {
  const vertices = poly.vertices.map(v => v.map(BigInt));
  const constraints = poly.constraints.map(row => row.map(BigInt));
  const scale = BigInt(poly.scale);
  const dot = (row, x) => row.reduce((s, a, i) => s + a*x[i], 0n);
  const sum = x => x.reduce((a,b) => a+b, 0n);
  function gcd(a,b) { while (b) [a,b] = [b,a%b]; return a<0n ? -a : a; }
  function reduce(x) { const g=x.reduce(gcd,0n); return x.map(n=>n/g); }
  const faceByKey = new Map(faces.map(face => [face.vertices.join(','), face]));
  const vertexSlacks = vertices.map(vertex => constraints.map(row => dot(row, vertex)));
  const start = vertices.map((_,i)=>i);
  let transitions = 0, zeroWeightSteps = 0, earlyApexHits = 0;
  function route(node, face, input) {
    const apex = node.v;
    const weight = sum(input);
    if (weight<=0n || constraints.some(row => dot(row,input)<0n)) throw Error('point fails a half-space');
    if (vertices[apex].every((coordinate,i) => coordinate*weight===input[i]*scale)) {
      earlyApexHits++;
      let descendant = node;
      while (descendant.root===undefined) descendant=Object.values(descendant.children)[0];
      return {root:descendant.root,numerators:new Map([[apex,1n]])};
    }
    if (node.root!==undefined) throw Error('terminal ray equality failed');
    const slacks = constraints.map(row=>dot(row,input));
    const va = vertexSlacks[apex];
    let h=-1;
    for (let i=0;i<va.length;i++) {
      if (va[i]>0n && (h<0 || slacks[i]*va[h]<slacks[h]*va[i])) h=i;
    }
    const numerator=scale*slacks[h], denominator=weight*va[h];
    if (numerator<0n || numerator>=denominator) throw Error('invalid exact minimum ratio');
    if (numerator===0n) zeroWeightSteps++;
    const reducedPoint=reduce(input.map((value,i)=>va[h]*value-slacks[h]*vertices[apex][i]));
    const factor=faceByKey.get(face.join(',')).factors[h];
    const choice=factor[1].find(([g])=>va[g]>0n && Object.hasOwn(node.children,g));
    if (!choice || dot(constraints[choice[0]],reducedPoint)!==0n) throw Error('routed inequality remains positive');
    const g=choice[0];
    transitions++;
    const child=route(node.children[g],face.filter(i=>vertexSlacks[i][g]===0n),reducedPoint);
    const entries=[...child.numerators];
    const childDenominator=sum(entries.map(entry=>entry[1]));
    const weights=entries.map(([i,z])=>[i,(denominator-numerator)*z]);
    weights.push([apex,numerator*childDenominator]);
    const divisor=weights.map(entry=>entry[1]).reduce(gcd,0n);
    return {root:child.root,numerators:new Map(weights.map(([i,w])=>[i,w/divisor]))};
  }
  function replay(input) {
    const result=route(tree,start,input);
    const simplex=tri.simplices[result.root], weights=[...result.numerators];
    const total=sum(weights.map(entry=>entry[1])), weight=sum(input);
    if (!weights.every(([i,w])=>simplex.includes(i) && w>=0n)) throw Error('invalid barycentric support');
    for (let j=0;j<10;j++) {
      if (sum(weights.map(([i,w])=>w*vertices[i][j]))*weight !== total*scale*input[j]) throw Error('barycentric reconstruction failed');
    }
  }
  vertices.forEach(replay);
  for (const cell of tri.simplices) replay(cell.map(i=>vertices[i]).reduce((a,b)=>a.map((v,i)=>v+b[i])));
  return {input_vertices:vertices.length,input_cell_barycenters:tri.simplices.length,transitions,zero_weight_steps:zeroWeightSteps,early_apex_hits:earlyApexHits};
}

const poly = boundJson("../polytope.json", bindings.geometry["polytope.json"]);
const tri = boundJson("../triangulation.json", bindings.geometry["triangulation.json"]);
const faces = bindings.face_parts.flatMap(name => boundJson("./" + name, bindings.files[name]));
const tree = boundJson("./coning-tree.json", bindings.files["coning-tree.json"]);
const terminalCells = boundJson("./terminal-cells.json", bindings.files["terminal-cells.json"]);
const computed = verifyRouter(poly, tri, faces, tree);
assert.deepEqual(computed, bindings.exact_replay);
const routeList = [];
function recordTerminals(node, prefix) {
  const labels = [...prefix, node.v];
  if (node.root !== undefined) routeList.push({simplex_id:node.root, routed_vertices:labels});
  else for (const child of Object.values(node.children)) recordTerminals(child, labels);
}
recordTerminals(tree, []);
routeList.sort((a,b) => a.simplex_id-b.simplex_id);
assert.deepEqual(routeList, terminalCells);
assert.deepEqual(routeList.map(leaf=>leaf.simplex_id), Array.from({length:1006}, (_,i)=>i));
const samples = testRationalRoutes(poly, tri, faces, tree);
assert.deepEqual(samples, bindings.rational_examples);
console.log(JSON.stringify({graph_key:poly.target,exact_replay:computed,rational_examples:samples},null,2));
