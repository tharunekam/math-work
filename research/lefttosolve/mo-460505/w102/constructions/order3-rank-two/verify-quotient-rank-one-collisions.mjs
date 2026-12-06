// Exact W102 rank-one quotient-host collision census; no dependencies.
// hist bins: >4 forced shorts in one host, collinear forced shorts, survives.
console.log(JSON.stringify((function replay(){
 const F=[0,1,2],mod=x=>((x%3)+3)%3, V=F.flatMap(x=>F.map(y=>[x,y])),P=V.flatMap(x=>V.map(y=>[...x,...y]));
 const add=(x,y)=>x.map((v,i)=>mod(v+y[i])),sub=(x,y)=>x.map((v,i)=>mod(v-y[i])),mul=(M,x)=>[mod(M[0]*x[0]+M[1]*x[1]),mod(M[2]*x[0]+M[3]*x[1])],det=M=>mod(M[0]*M[3]-M[1]*M[2]),I=[1,0,0,1],enc=x=>x.reduce((s,y)=>3*s+y,0);
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const M=V.flatMap(([a,b])=>F.map(c=>[a,b,c,mod(-a)]));
 const ok=(m,n)=>F.every(u=>det(add(sub(m,n),I.map(x=>u*x)))!==0);
 const edges=[],tri=[];for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++)if(ok(M[i],M[j])){edges.push([i,j]);for(let k=j+1;k<M.length;k++)if(ok(M[i],M[k])&&ok(M[j],M[k]))tri.push([i,j,k]);}
 assert(edges.length===81&&tri.length===27,"kernel coset graph");
 function family(t,m,b){let out=[];for(let r=0;r<3;r++){out.push({m,b,pts:new Set(V.map(j=>enc([...add(mul(m,j),b),...j])))});m=add(m,I);b=sub(b,mul(m,t));}return out;}
 function check(hosts){let shorts=new Set;for(let i=0;i<hosts.length;i++)for(let j=i+1;j<hosts.length;j++){let a=[...hosts[i].pts].filter(p=>hosts[j].pts.has(p));assert(a.length===1,"intersection");shorts.add(a[0]);}if(hosts.some(h=>[...h.pts].filter(p=>shorts.has(p)).length>4))return 0;const a=[...shorts];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){const p=enc(add(P[a[i]],P[a[j]]).map(x=>mod(-x)));if(shorts.has(p))return 1;}return 2;}
 function check2(hosts){const s=new Map;for(let i=0;i<hosts.length;i++)for(let j=i+1;j<hosts.length;j++){const A=hosts[i],B=hosts[j],d=sub(A.m,B.m),b=sub(B.b,A.b),D=det(d);assert(D!==0,"singular difference");const y=mul([d[3],mod(-d[1]),mod(-d[2]),d[0]].map(x=>mod(x*D)),b),x=add(mul(A.m,y),A.b),p=[...x,...y];s.set(enc(p),p);}
 const a=[...s.values()];for(const H of hosts){let count=0;for(const p of a){const x=add(mul(H.m,p.slice(2)),H.b);if(x[0]===p[0]&&x[1]===p[1])count++;}if(count>4)return 0;}
 for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++)if(a[i].every((x,l)=>mod(x+a[j][l]+a[k][l])===0))return 1;return 2;}
 const report=[];for(const t of [[0,1],[1,0],[1,1],[1,2]])for(const [n,sets] of [[2,edges],[3,tri]]){let hist=[0,0,0];for(const ids of sets){const dfs=(hs,i)=>{if(i===n){const c=check(hs);assert(c===check2(hs),"independent predicate disagreement");hist[c]++;return;}for(const b of V)dfs(hs.concat(family(t,M[ids[i]],b)),i+1)};dfs([],0)}
 assert(hist.join() === (n===2?"2187,4374,0":"19683,0,0"),"unexpected result");report.push({t,n,sets:sets.length,hist});}
 return report;
})()));
