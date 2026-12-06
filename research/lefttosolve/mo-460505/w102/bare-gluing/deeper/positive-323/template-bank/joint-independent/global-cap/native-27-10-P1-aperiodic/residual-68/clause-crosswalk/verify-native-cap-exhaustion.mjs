export function verifyNativeCapChoiceTree(g,rows,clauses,nonshort,search,geometry){
 const N=g.N,nons=new Set;for(let i=0;i<N;i++)if(nonshort[i]||g.D[i]>0)nons.add(i);
 const norbs=k=>{const d=Math.floor(k/N),t=k%N;return t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d];},norm=(d,t)=>N*(t?Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]):d)+t;
 const possible=new Set;for(const lane of rows)for(const h of lane)for(const[d,t]of h.cells)possible.add(norm(d,t));for(const h of g.hosts)for(const[d,t]of h.cells)possible.add(norm(d,t));
 const active=clauses.map(c=>c.some(k=>norbs(k).some(d=>g.D[d]>=0&&g.D[d]!==k%N))?null:c.filter(k=>!norbs(k).some(d=>g.D[d]===k%N))).filter(c=>c!==null&&c.every(k=>possible.has(k)));
 const known=new Map;function extra(h){const tag=h.support+','+h.id;if(!known.has(tag))known.set(tag,new Set(h.cells.map(([d,t])=>norm(d,t))));return known.get(tag);}
 const summary={relevant_clause_count:active.length,verified_cut_nodes:0,verified_branch_nodes:0,verified_empty_supports:0,completely_excluded_children:[],unclassified:[]};
 function walk(node,models,route){if(!node||node.status==='budget'||node.status==='depth'||node.status==='full partial-design assignment'){summary.unclassified.push(route);return false;}
  const s=node.support;if(!Number.isInteger(s)||models.some(h=>h.support===s))throw Error('Incorrect compulsory support');
  const facts=new Set(models.flatMap(h=>[...extra(h)])),need=active.map(c=>c.filter(k=>!facts.has(k)));
  if(need.some(c=>!c.length))throw Error('An enrolled node itself violates an original clause');
  const byKey=new Map;for(const c of need){if(!byKey.has(c[0]))byKey.set(c[0],[]);byKey.get(c[0]).push(c);}
  const eligible=[];for(const h of rows[s]){const selected=[...models,h];if(!geometry(g,selected,nons))continue;
   const forced=new Set([1,...selected.flatMap(h=>h.short)]);for(const[a,b]of[[38,85],[119,1310],[314,1260],[423,460],[870,884]])if(forced.has(a)||forced.has(b)){forced.add(a);forced.add(b);}if(forced.size>112)continue;
   const H=extra(h);let bad=false;for(const key of H){if((byKey.get(key)||[]).some(c=>c.every(x=>H.has(x)))){bad=true;break;}}if(!bad)eligible.push(h);}
  if(node.status==='empty'){if(eligible.length)throw Error('False empty support '+s+' at '+JSON.stringify(route));summary.verified_empty_supports++;return true;}
  if(!['open','exhausted'].includes(node.status)||JSON.stringify(eligible.map(h=>h.id))!==JSON.stringify(node.admissible))throw Error('Wrong original option coverage');
  summary.verified_branch_nodes++;const pieces=node.tested;if(pieces.length>eligible.length||new Set(pieces.map(q=>q[0])).size!==pieces.length)throw Error('Duplicate signed branch');let finished=pieces.length===eligible.length;
  for(const [k,child]of pieces){const h=eligible.find(a=>a.id===k);if(!h)throw Error('Unknown child');const path=[...route,[s,k]],complete=walk(child,[...models,h],path);if(complete){summary.verified_cut_nodes++;if(route.length<=1)summary.completely_excluded_children.push(path);}else finished=false;}
  if(node.status==='exhausted'&&!finished)throw Error('False exhaustion claim');return finished;
 }
 summary.root_exhausted=walk(search.tree,g.hosts,[]);return summary;
}
