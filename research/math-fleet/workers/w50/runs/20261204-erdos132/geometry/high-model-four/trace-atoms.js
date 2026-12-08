'use strict';
function symmetricTraceAtoms(rows,pairs,F){
 const cs=[[2n],[0n,1n]],polys=new Map(),basis=[],src=[...rows.flatMap(z=>z.polys||[]),...pairs.edges.flatMap(z=>z[2]||[])];
 for(const s of new Set(src)){const p=s.split(',').map(BigInt),n=(p.length-1)/2;if(!Number.isInteger(n)||p.some((c,i)=>p.at(-1-i)!==c))throw Error('reciprocal polynomial required');while(cs.length<=n)cs.push(F.sub(F.shift(cs.at(-1),1),cs.at(-2)));let h=[p[n]];for(let i=1;i<=n;i++)h=F.add(h,cs[i].map(c=>c*p[n+i]));polys.set(s,F.prim(h));}
 for(let f of polys.values()){for(let i=0;i<basis.length&&f.length>1;i++){const g=basis[i],d=F.gcd(f,g);if(d.length<=1)continue;f=F.quo(f,d);if(d.length!==g.length){basis[i]=d;basis.push(F.quo(g,d));}}if(f.length>1)basis.push(f);}
 function max(adj){let best=0;function go(k,p){best=Math.max(best,k);for(let i=0;i<p.length&&k+p.length-i>best;i++)go(k+1,p.slice(i+1).filter(j=>adj[p[i]].has(j)));}go(0,adj.map((_,i)=>i));return best;}
 function grade(support){const active=s=>s===null||s.some(q=>support.has(q)),neighbors=pairs.wild.map(()=>new Set()),other=rows.filter(z=>z.polys!==null&&active(z.polys));
  for(const [i,j,s] of pairs.edges)if(active(s)){neighbors[i].add(j);neighbors[j].add(i);}
  const upper=max(neighbors)+other.length;
  return {upper,triples:[...pairs.wild,...other.map(t=>[t.i,t.j,t.k])]};
 }
 const generic=grade(new Set()).upper;if(generic>10)throw Error('unclosed generic symmetric sector');const atoms=[],hist={};
 for(const f of basis){const support=new Set([...polys].filter(([,g])=>F.gcd(g,f).length===f.length).map(([s])=>s)),row=grade(support);
  hist[row.upper]=(hist[row.upper]||0)+1;if(row.upper>10)atoms.push({f:f.join(','),...row});
 }atoms.sort((a,b)=>a.f.localeCompare(b.f,'en'));return {generic,basis:basis.length,hist,atoms};
}
module.exports={symmetricTraceAtoms};
