import fs from 'node:fs';
import {createHash} from 'node:crypto';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

function verify947(poly,tri,facets,actions,old,donors,packet) {
 const check=(test,label)=>{if(!test)throw new Error(label)};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const dot=(a,b)=>a.reduce((s,x,i)=>s+BigInt(x)*BigInt(b[i]),0n);
 const sorted=a=>[...a].sort((x,y)=>x-y);
 const cells=tri.simplices,verts=poly.vertices;
 check(cells.length===1006&&verts.length===78&&facets.length===cells.length,"polytope size");
 const baseline=new Set(old.complete_ids);check(baseline.size===906,"old coverage");
 check(donors.length===36,"new base donors");
 for(const d of donors){check(!baseline.has(d.root)&&d.complete&&d.unresolved_volume==="0"&&d.unresolved_leaves===0,"invalid new donor");baseline.add(d.root);}
 const missing=cells.map((_,i)=>i).filter(i=>!baseline.has(i));
 check(baseline.size===942&&missing.length===64&&packet.baseline_complete===942,"baseline cardinality");
 for(const [k,cell] of cells.entries()){const forms=facets[k];check(cell.length===10&&new Set(cell).size===10&&forms.length===10,"cell structure");for(const [i,face] of forms.entries()){check(face.length===10,"facet length");
 for(const [j,v]of cell.entries()){const prod=dot(face,verts[v]);check(i===j?prod>0n:prod===0n,"facet fail "+k)}}}
 const edges=poly.graphs.find(g=>g.key===poly.target).edges;
 const edge=(a,b)=>a<b?a+","+b:b+","+a;const graph=new Set(edges.map(([a,b])=>edge(a,b)));const vertex=new Set(verts.map(v=>v.join(",")));
 check(actions.length===4&&same(actions[0],[0,1,2,3,4,5,6,7,8,9]),"group size");
 for(const g of actions){check(same(sorted(g),actions[0])&&g.every((x,i)=>g[x]===i),"invalid permutation");for(const [a,b]of edges)check(graph.has(edge(g[a],g[b])),"graph mismatch");for(const v of verts)check(vertex.has(g.map(i=>v[i]).join(",")),"polytope map");for(const h of actions)check(actions.some(k=>same(k,g.map(i=>h[i]))),"group closure");}
 const done=new Set();let simple=0,dual=0,boxes=0,strictProducts=0;
 for(const tree of packet.certificates){const {root,order,rays}=tree;check(missing.includes(root)&&!done.has(root)&&same(sorted(order),[1,2,3]),"new cell");done.add(root);
 const used=new Set();function traverse(depth,path,rows){check(depth<3,"open strict intersection");const g=actions[order[depth]];const points=cells[root].map(v=>g.map(j=>verts[v][j]));for(const cid of missing){const A=[...rows,...facets[cid].map(r=>points.map(p=>dot(r,p)))];boxes++;if(A.some(r=>r.every(z=>z<=0n))){simple++;continue;}const child=[...path,cid];const key=child.join(",");if(!Object.hasOwn(rays,key)){traverse(depth+1,child,A);continue;}
 const ray=rays[key];check(ray.length>0&&ray.every(([i,n])=>Number.isInteger(i)&&i>=0&&i<A.length&&/^[1-9]\d*$/.test(n)),"multiplier format");check(!used.has(key),"duplicate ray");used.add(key);for(let j=0;j<10;j++)check(ray.reduce((s,[i,n])=>s+BigInt(n)*A[i][j],0n)<=0n,"separation sign");dual++;
 }}
 traverse(0,[],[]);check(used.size===Object.keys(rays).length,"unused dual");
 }
 for(const[k,w]of Object.entries(packet.witnesses)){const id=+k;check(missing.includes(id)&&!done.has(id)&&w.roots[0]===id&&w.roots.length===4&&w.roots.every(x=>missing.includes(x)),"wrong witness root");done.add(id);
 const weights=w.weights.map(BigInt);check(weights.length===10&&weights.every(v=>v>0n),"interior weights");const p=Array.from({length:10},(_,j)=>weights.reduce((s,a,i)=>s+a*BigInt(verts[cells[id][i]][j]),0n));
 for(const [gi,g]of actions.entries()){const v=g.map(j=>p[j]);check(facets[w.roots[gi]].every(f=>dot(f,v)>0n),"strict image");for(const b of baseline){check(facets[b].some(f=>dot(f,v)<0n),"older closed cell contains image");strictProducts++;}}
 }
 check(same(sorted(packet.added),sorted(packet.certificates.map(p=>p.root)))&&packet.added.length===5&&Object.keys(packet.witnesses).length===59&&done.size===64,"final cardinality");
 return {baseline:942,added:sorted(packet.added),complete:947,remaining:59,automorphisms:4,oriented_facets:10060,strict_exterior_checks:strictProducts,recursive_boxes:boxes,coordinatewise_exclusions:simple,integer_dual_exclusions:dual};
}

const here=path.dirname(fileURLToPath(import.meta.url));
const ten=path.dirname(here);
const read=(base,name)=>JSON.parse(fs.readFileSync(path.join(base,name),'utf8'));
const donors=read(here,'new-donors.json');
for(const donor of donors){
  const receipt=fs.readFileSync(path.join(ten,'hosted-regions','root-'+donor.root+'-receipt.json'));
  const gitHash=createHash('sha1').update('blob '+receipt.length+'\0').update(receipt).digest('hex');
  if(gitHash!==donor.git_blob)throw Error('receipt Git digest '+donor.root);
  const parsed=JSON.parse(receipt);
  for(const k of Object.keys(parsed))if(parsed[k]!==donor[k])throw Error('mismatching donor '+donor.root+':'+k);
  const proof=fs.readFileSync(path.join(ten,'hosted-regions','root-'+donor.root+'.json'));
  if(createHash('sha256').update(proof).digest('hex')!==donor.sha256)throw Error('proof digest '+donor.root);
}
const result=verify947(read(ten,'polytope.json'),read(ten,'triangulation.json'),read(ten,'simplex-facet-forms.json'),read(ten,'symmetry-cover.json').automorphisms,read(ten,'complement-symmetry-906-receipt.json'),donors,read(here,'certificate.json'));
if(JSON.stringify(result)!==JSON.stringify(read(here,'verification.json')))throw Error('receipt disagreement');
console.log(JSON.stringify(result,null,2));
