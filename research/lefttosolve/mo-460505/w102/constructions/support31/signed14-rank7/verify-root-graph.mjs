// Exact labeled root graph of the remaining weighted residue cap.
function rootGraph(){
 const ok=(b,m)=>{if(!b)throw Error(m)};
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)%3;
 const norm=v=>{let u=v.map(x=>(x%3+3)%3),s=u.find(x=>x)||0;return u.map(x=>x*s%3)};
 const key=v=>v.join("");
 const F=["1112121","1112212","1121112","1121221","1211111","1211222","1222122","1222211"].map(s=>[...s].map(Number)),a=[1,2,1,2,2,1,2,1];
 const R=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>+(i===j))).concat([[1,1,1,1,0,0,0],[0,0,1,2,0,1,1],[0,1,0,2,1,0,2],[0,1,2,0,2,1,0],[1,0,0,2,2,2,0],[1,0,2,0,1,0,1],[1,2,0,0,0,1,2]]);
 const T=v=>F.map((h,i)=>a[i]*dot(h,v)%3),edges=[],labels=new Set(),secants=new Set();
 for(let i=0;i<14;i++)for(let j=i+1;j<14;j++)for(let k of [1,2]){let v=norm(T(R[i].map((x,l)=>x+k*R[j][l])));ok(!secants.has(key(v)),"unique secant");secants.add(key(v));let s=v.map((x,l)=>x?l:-1).filter(l=>l>=0);if(s.length===2){ok(i<7&&j>=7&&v[s[0]]+v[s[1]]===3,"bipartite root");ok(!labels.has(s.join(",")),"unique root");labels.add(s.join(","));edges.push([i,j,s])}}
 ok(edges.length===28&&labels.size===28,"all K8 edges");
 for(let i=0;i<14;i++){let incident=edges.filter(([a,b])=>i===a||i===b);ok(incident.length===4&&new Set(incident.flatMap(e=>e[2])).size===8,"perfect matching")}
 const N=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>j+7).filter(j=>!edges.some(([a,b])=>a===i&&b===j)));
 ok(N.every(s=>s.length===3),"Fano lines");for(let i=7;i<14;i++)for(let j=i+1;j<14;j++)ok(N.filter(s=>s.includes(i)&&s.includes(j)).length===1,"Fano pair");
 // Graph root-space patterns of rank 3: clique components of size>=2, total sum(size-1)=3.
 const types=[[4],[3,2],[2,2,2]].map(c=>({sizes:c,rank:c.reduce((s,x)=>s+x-1,0),roots:c.reduce((s,x)=>s+x*(x-1)/2,0),freeHyperplanes:8-c.reduce((s,x)=>s+x,0)}));
 ok(types.every(t=>t.rank===3&&t.freeHyperplanes>=2),"root host incidence");
 return {edges,FanoLines:N,rootGeneratedHostTypes:types};
}
console.log(JSON.stringify(rootGraph()));
