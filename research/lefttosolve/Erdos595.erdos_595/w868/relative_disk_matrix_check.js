// Exact finite regression; no Lean verification.
function regression(){
 let cases=0, triangles=0,rankChecks=0, h1Checks=0, deletionCases=0,k4Checks=0,paletteChecks=0;
 const key=(a,b)=>a<b?a+","+b:b+","+a;
 const assert=(v,m)=>{if(!v)throw Error(m)};
 function rank(cols,p){const piv=new Map();let r=0;const mod=x=>((x%p)+p)%p;for(const c of cols){let v=new Map([...c].map(([i,x])=>[i,mod(x)]).filter(([,x])=>x));while(v.size){let i=Math.min(...v.keys()),a=v.get(i);if(!piv.has(i)){let inv=1;while(mod(inv*a)!==1)inv++;for(let [k,x] of v)v.set(k,mod(x*inv));piv.set(i,v);r++;break}for(let [k,x] of piv.get(i)){let y=mod((v.get(k)||0)-a*x);if(y)v.set(k,y);else v.delete(k)}}}return r}
 const values=[-2,-1,0,1,2];for(const a of values)for(const b of values)for(const c of values)for(const d of values){
 const A=[[a,b],[c,d]], edges=new Map(), adj=Array.from({length:7},()=>new Set()), intended=new Set(), colors=new Map(), rows=[];
 const newV=()=>{adj.push(new Set());return adj.length-1};function edge(x,y,col){assert(x!==y,"loop");let k=key(x,y);if(!edges.has(k)){edges.set(k,edges.size);adj[x].add(y);adj[y].add(x);colors.set(k,col)}return k}
 const squares=[[0,1,2,3,0],[0,4,5,6,0]];const hostKeys=new Set();for(const w of squares)for(let j=0;j<4;j++)hostKeys.add(edge(w[j],w[j+1],j%2));
 for(let i=0;i<2;i++){let w=[0];for(let j=0;j<2;j++){const v=A[j][i],sq=v<0?[...squares[j]].reverse():squares[j];for(let k=0;k<Math.abs(v);k++)w.push(...sq.slice(1))}if(w.length===1)w=[0,1,0,1,0];w.pop();const m=w.length,apex=newV(),ps=w.map(newV),ts=w.map(newV),blocked=new Set(),privateKeys=new Set(),before=edges.size;for(let j=0;j<m;j++){privateKeys.add(edge(apex,ps[j],0));privateKeys.add(edge(w[j],ps[j],0))}
 for(let j=0;j<m;j++){const q=(j+1)%m,t=ts[j],ring=[apex,ps[j],w[j],w[q],ps[q]];blocked.add(key(w[j],w[q]));for(let k=0;k<5;k++){privateKeys.add(edge(t,ring[k],k===2?0:1));const tri=[t,ring[k],ring[(k+1)%5]].sort((x,y)=>x-y).join(",");assert(!intended.has(tri),"duplicate face");intended.add(tri)}}
 assert(edges.size-before===7*m,"private count");rows.push({blocked,privateKeys,m})}
 const actual=[];for(let x=0;x<adj.length;x++)for(const y of adj[x])if(y>x)for(const z of adj[y])if(z>y&&adj[x].has(z)){const ks=[key(x,y),key(y,z),key(x,z)];assert(intended.has([x,y,z].join(",")),"unexpected triangle");assert(new Set(ks.map(k=>colors.get(k))).size>1,"mono");paletteChecks++;for(const q of adj[x])if(q>z){assert(!(adj[y].has(q)&&adj[z].has(q)),"K4");k4Checks++}actual.push({ks,col:new Map([[edges.get(ks[0]),1],[edges.get(ks[1]),1],[edges.get(ks[2]),-1]])})}
 assert(actual.length===intended.size,"triangle count");triangles+=actual.length;cases++;
 const deletionSets=[new Set(),...rows.map(r=>new Set([r.privateKeys.values().next().value])),...hostKeys.values()].map(x=>x instanceof Set?x:new Set([x]));
 for(const D of deletionSets){deletionCases++;let intact=[];for(let i=0;i<2;i++)if(![...D].some(k=>rows[i].blocked.has(k)||rows[i].privateKeys.has(k)))intact.push(i);const surviving=actual.filter(t=>!t.ks.some(k=>D.has(k)));for(let p of [2,3,5]){const ar=rank(intact.map(i=>new Map(A.map((row,j)=>[j,row[i]]))),p), br=rank(surviving.map(t=>t.col),p);assert(surviving.length-br===intact.length-ar,"nullity");rankChecks++;if(D.size===0){assert(edges.size-adj.length+1-br===2-ar,"H1");h1Checks++}}}
 }
 return {cases,triangles,rankChecks,h1Checks,deletionCases,k4Checks,paletteChecks,failedAssertions:0}
}
console.log(JSON.stringify(regression()));
