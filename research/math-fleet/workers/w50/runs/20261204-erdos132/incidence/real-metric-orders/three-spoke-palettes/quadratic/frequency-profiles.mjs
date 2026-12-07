const safe=x=>{const y=Number(x);if(!Number.isSafeInteger(y)||BigInt(y)!==x)throw Error("quadratic coefficient out of range");return y};
const K=(a,b=0)=>[a,b], add=(a,b)=>K(safe(BigInt(a[0])+BigInt(b[0])),safe(BigInt(a[1])+BigInt(b[1]))),sub=(a,b)=>K(safe(BigInt(a[0])-BigInt(b[0])),safe(BigInt(a[1])-BigInt(b[1]))),mul=(a,b)=>K(safe(BigInt(a[0])*BigInt(b[0])+3n*BigInt(a[1])*BigInt(b[1])),safe(BigInt(a[0])*BigInt(b[1])+BigInt(a[1])*BigInt(b[0]))),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],sq=a=>mul(a,a),z=K(0),four=K(4);
const lo=K(2,-1),hi=K(2,1),L=[lo,K(1),K(2),hi,K(6)],L0=[z,...L];
const profiles=new Map(),pareto={};
function graph(d,e,m,line){
 const g=sub(add(d,e),m),det=sub(mul(four,mul(d,e)),sq(g)),u=p=>sub(add(p[0],d),p[1]),v=p=>sub(add(p[0],e),p[2]);
 const F=(x,y)=>line?sq(x):sub(add(mul(e,sq(x)),mul(d,sq(y))),mul(g,mul(x,y))),den=line?mul(four,d):det;
 if(eq(den,z))return;
 const V=L0.flatMap(r=>L0.flatMap(t=>L0.map(s=>[r,t,s]))).filter(p=>(!line||eq(p[0],p[2]))&&eq(mul(den,p[0]),F(u(p),v(p))));
 const D=V.map(p=>V.map(q=>L.findIndex(f=>eq(mul(den,f),F(sub(u(p),u(q)),sub(v(p),v(q)))))));
 const tgt=L.findIndex(t=>eq(t,d)),good=(i,j)=>D[i][j]!==-1,hit=(i,j)=>D[i][j]===tgt;
 let cliques=0,largest=0,maxDeg=0,maxExcess=-Infinity,anyBad=false;function dfs(vs,sel,edges){cliques++;largest=Math.max(largest,sel.length);maxExcess=Math.max(maxExcess,edges-sel.length);if(edges>sel.length)anyBad=true;for(let h=0;h<vs.length;h++){let i=vs[h];dfs(vs.slice(h+1).filter(j=>good(i,j)),sel.concat(i),edges+sel.filter(j=>hit(i,j)).length)}}
 dfs(V.map((_,i)=>i),[],0);
 const sig=a=>a[0]===0?Math.sign(a[1]):a[1]===0||a[0]*a[1]>0?Math.sign(a[0]):Math.sign(a[0])*Math.sign(a[0]*a[0]-3*a[1]*a[1]);
 if(sig(den)>0) {function scan(vs,sel,hist){let n=sel.length, key=n+':'+hist;if(!profiles.has(key))profiles.set(key,{n,hist:hist.slice(),d,e,m,line,sel:sel.map(i=>V[i])});for(let h=0;h<vs.length;h++){let i=vs[h],q=hist.slice();for(let j of sel)q[D[i][j]]++;scan(vs.slice(h+1).filter(j=>good(i,j)),sel.concat(i),q)}}scan(V.map((_,i)=>i),[],[0,0,0,0,0]);}
 const deg=D.map(r=>r.filter(x=>x===tgt).length);maxDeg=Math.max(0,...deg);
 const seen=new Set();let exc=0;for(let i=0;i<V.length;i++)if(!seen.has(i)){let q=[i],ds=0;seen.add(i);for(let j=0;j<q.length;j++){ds+=deg[q[j]];for(let t=0;t<V.length;t++)if(hit(q[j],t)&&!seen.has(t)){seen.add(t);q.push(t)}}exc=Math.max(exc,ds/2-q.length)}
 return {line,d,e,m,V:V.length,cliques,largest,maxDeg,maxExcess,anyBad,pseudoExcess:exc}}
let rows=[];for(let d of L){rows.push(graph(d,z,d,true));for(let e of L)for(let m of L){let row=graph(d,e,m,false);if(row)rows.push(row)}}
const all=[...profiles.values()].map(({n,hist})=>({n,hist})).sort((a,b)=>a.n-b.n||a.hist.join(',').localeCompare(b.hist.join(',')));
console.log(JSON.stringify({profileCount:all.length,profiles:all},null,2));
