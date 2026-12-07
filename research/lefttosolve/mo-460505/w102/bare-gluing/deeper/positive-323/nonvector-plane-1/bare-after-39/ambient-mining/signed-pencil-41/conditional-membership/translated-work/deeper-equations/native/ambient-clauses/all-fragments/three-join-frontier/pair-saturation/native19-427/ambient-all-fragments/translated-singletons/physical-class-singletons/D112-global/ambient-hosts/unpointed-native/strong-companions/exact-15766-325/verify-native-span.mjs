function verify(part,ledger){
  const points=r=>[...r.short_axes,...r.ordinary_axes].sort((a,b)=>a-b);
  const ternary=x=>Array.from({length:7},(_,j)=>Math.floor(x/3**j)%3);
  const neg=x=>ternary(x).reduce((n,t,j)=>n+((3-t)%3)*3**j,0);
  const polar=(p,v)=>ternary(p).reduce((s,a,j)=>s+a*ternary(v)[j],0)%3;
  const dirs=Array.from({length:2186},(_,i)=>i+1).filter(i=>i<neg(i));
  if(dirs.length!==1093)throw Error("wrong projective space");
  const excluded=new Set(ledger.all_certified_group45_cases.map(r=>r.id));
  const rows=part.all_eligible_group45_marks, primary=points(part.group15_mark);
  if(rows.length!==83 || new Set(rows.map(r=>r.id)).size!==83 || primary.length!==13)throw Error("mark catalogue");
  const remaining=rows.filter(r=>!excluded.has(r.id)),by=new Map();
  for(const r of remaining){
    const secondary=points(r),intersection=secondary.filter(p=>primary.includes(p));
    if(intersection.length)throw Error("unexcluded common projective point");
    const joint=[...new Set([...primary,...secondary])];
    const planes=dirs.filter(v=>joint.every(p=>polar(p,v)===0));
    if(planes.length!==1)throw Error("joint rank differs from six");
    if(!by.has(planes[0]))by.set(planes[0],new Map());
    const hosts=by.get(planes[0]);if(!hosts.has(r.host))hosts.set(r.host,[]);
    hosts.get(r.host).push(r.id);
  }
  const universe=dirs.filter(v=>[...primary,45,263].every(p=>polar(p,v)===0));
  if(String(universe)!=="282,891,1173,1455")throw Error("invalid four hyperplanes");
  const result=Object.fromEntries([...by].sort((a,b)=>a[0]-b[0]).map(([v,hs])=>[v,Object.fromEntries([...hs].sort((a,b)=>a[0]-b[0]))]));
  if(String(Object.keys(result))!=="891,1173,1455"||String(Object.keys(result[1455]))!=="110971"||String(result[1455][110971])!=="9171,9172")throw Error("geometry options changed");
  return {original_marked_alternatives:rows.length,excluded_marked_alternatives:excluded.size,remaining_marked_alternatives:remaining.length,remaining_geometries:new Set(remaining.map(r=>r.host)).size,normal_to_hosts_and_marks:result,unique_common_hyperplane:true,all_surviving_projective_planes_disjoint:true,ruled_out_joint_hyperplane:282};
}

import fs from "node:fs";
const [partition,coverage,conclusion] = process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f,"utf8")));
const actual=verify(partition,coverage);
if(JSON.stringify(actual)!==JSON.stringify(conclusion.geometry))throw Error("recorded spectrum differs");
const labels=Object.entries(conclusion.signed_281_totals_by_hyperplane);
const vectors=n=>Array.from({length:7},(_,j)=>Math.floor(n/3**j)%3);
const dot=(n,p)=>vectors(n).reduce((a,v,i)=>a+v*vectors(p)[i],0)%3;
const seen=new Set();
for(const [normal,totals] of labels)for(const t of totals){
    const normals=[282,891,1173,1455].filter(n=>dot(n,t)===0);
    if(String(normals)!==normal || seen.has(t))throw Error("incorrect signed spectrum");
    seen.add(t);
}
if(seen.size!==coverage.remaining_signed_totals_at_native_hole_281)throw Error("hole domain coverage mismatch");
console.log(JSON.stringify(actual));
