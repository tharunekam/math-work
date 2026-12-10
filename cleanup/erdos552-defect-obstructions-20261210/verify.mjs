// Exact finite regression and local quotient enumeration; no Lean checker.
function verify() {
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const range=n=>Array.from({length:n},(_,i)=>i);
  const pop=n=>{let c=0;while(n){n&=n-1;c++}return c};
  const pairSets=[...range(6).map(i=>[i,(i+1)%6]),...range(3).map(i=>[i,i+3])];
  const opts=range(9).map(i=>range(512).filter(s=>!(s&(1<<i))&&pop(s)===4&&range(6).every(x=>pairSets.reduce((a,p,j)=>a+Number(Boolean(s&(1<<j))&&p.includes(x)),0)===2-pairSets[i].filter(y=>[1,5].includes((x-y+6)%6)).length)));
  assert(opts.map(x=>x.length).join()==="4,4,4,4,4,4,1,1,1","row inventories");
  const sol=[];let nodes=0;
  function rec(rows){nodes++;let i=rows.length;if(i===9){for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)if(pairSets[a].filter(x=>pairSets[b].includes(x)).length+pop(rows[a]&rows[b])!==2)return;sol.push(rows);return;}for(const s of opts[i])if(rows.every((v,j)=>Boolean(v&(1<<i))===Boolean(s&(1<<j))))rec([...rows,s]);}
  rec([]);assert(sol.length===1,"unique quotient");
  const expected=[[2,4,6,7],[3,5,7,8],[0,4,6,8],[1,5,6,7],[0,2,7,8],[1,3,6,8],[0,2,3,5],[0,1,3,4],[1,2,4,5]];
  assert(sol[0].every((s,i)=>s===expected[i].reduce((m,j)=>m|(1<<j),0)),"quotient table");
  const make=n=>Array.from({length:n},()=>new Set());
  const add=(g,a,b)=>{assert(a!==b,"loop");g[a].add(b);g[b].add(a);};
  const g=make(16);
  for(let i=0;i<6;i++){add(g,0,i+1);add(g,i+1,(i+1)%6+1);}
  for(let i=0;i<9;i++){for(const x of pairSets[i])add(g,i+7,x+1);for(const j of expected[i])add(g,i+7,j+7);}
  assert(g.every(s=>s.size===6),"quotient degree");
  for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)assert([...g[i]].filter(x=>g[j].has(x)).length===2,"quotient codegree");
  const cert=[[0,2,1,6],[0,2,3,4],[0,3,4,5],[0,3,9,4],[0,5,11,6],[1,2,7,13],[1,7,9,13],[1,6,11,7],[2,3,9,7],[4,5,11,9],[7,11,9,13]];
  const parity=new Set();for(const c of cert){assert(new Set(c).size===4,"not simple cycle");for(let j=0;j<4;j++){const a=c[j],b=c[(j+1)%4];assert(g[a].has(b),"cycle nonedge");const e=[a,b].sort((a,b)=>a-b).join(",");if(parity.has(e))parity.delete(e);else parity.add(e);}}
  assert(cert.length%2===1&&parity.size===0,"parity obstruction");
  const cycle=(ns)=>{const h=make(ns.reduce((a,b)=>a+b,0));let o=0;for(const n of ns){for(let i=0;i<n;i++)add(h,o+i,o+(i+1)%n);o+=n;}return h};
  const projective=q=>{const pts=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)pts.push([1,a,b]);for(let a=0;a<q;a++)pts.push([0,1,a]);pts.push([0,0,1]);const n=pts.length,h=make(2*n);for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(pts[i].reduce((s,a,k)=>s+a*pts[j][k],0)%q===0)add(h,i,n+j);return h};
  const graphs=[[3],[5],[6],[7],[8],[5,6],[3,3,3,3]].map(cycle).concat([2,3,5,7].map(projective));
  let cases=0,bandCases=0,pairChecks=0,seed=123456;
  const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  for(const h of graphs){const n=h.length,k=h[0].size,d=n-1-k*(k-1),D=make(n);assert(h.every(s=>s.size===k),"regular");for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const c=[...h[i]].filter(x=>h[j].has(x)).length;assert(c<=1,"C4");if(c===0)add(D,i,j);pairChecks++;}assert(D.every(s=>s.size===d),"defect degree");
    const count=n<=14?2**n:1024;
    for(let z=0;z<count;z++){const U=range(n).map(i=>n<=14?Boolean(z&(1<<i)):rnd()%97<z%97);const u=U.filter(Boolean).length;const a=h.map(s=>[...s].filter(x=>U[x]).length);let cut=0;for(let i=0;i<n;i++)if(U[i])for(const j of D[i])if(!U[j])cut++;
      const normNumerator=n*a.reduce((s,x)=>s+x*x,0)-k*k*u*u;
      assert(n*cut===(n-k*k)*u*(n-u)+normNumerator,"cut identity");
      const rem=(k*u)%n;assert(normNumerator>=rem*(n-rem),"integer variance");
      if(n>=(k+1)**2&&u>=2&&u<=n-2){assert(cut>d,"strict min-cut");bandCases++;}
      cases++;
    }
  }
  let endpointChecks=0;for(let k=2;k<=1000;k++)for(let c=0;c<=10;c++)for(const n of [(k+c+1)**2,(k+c+3)**2-1]){const d=n-1-k*(k-1);assert(2*(n-k*k)*(n-2)>d*n,"band inequality");endpointChecks++;}
  return {localRowCounts:opts.map(x=>x.length),localSearchNodes:nodes,quotientCompletions:sol.length,parityCycles:cert.length,graphInstances:graphs.length,pairChecks,subsetChecks:cases,strictBandSubsetChecks:bandCases,bandEndpointChecks:endpointChecks};
}
console.log(JSON.stringify(verify(),null,2));
