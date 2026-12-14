function audit(){
 let cases=0,degrees=0,wedges=0,triangles=0,bandChecks=0;
 function check(x){if(!x)throw Error("assertion failed")}
 function graph(p,labels,edges){
   const l=labels.length,n=l*p,adj=Array.from({length:n},()=>[]);
   const id=(a,x)=>a*p+x;
   for(const [a,b] of edges)for(let x=0;x<p;x++){
     const y=((labels[a]*labels[b]-x)%p+p)%p;
     adj[id(a,x)].push(id(b,y));adj[id(b,y)].push(id(a,x));
   }
   const base=Array(l).fill(0), es=new Set(edges.map(([a,b])=>a*l+b));
   for(const [a,b] of edges){base[a]++;base[b]++}
   let seen=new Set(),tri=0,expected=0;
   for(let v=0;v<n;v++){
     check(adj[v].length===base[Math.floor(v/p)]&&new Set(adj[v]).size===adj[v].length&&!adj[v].includes(v));degrees++;
     const a=adj[v];
     for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
       let u=Math.min(a[i],a[j]),w=Math.max(a[i],a[j]),key=u*n+w;check(!seen.has(key));seen.add(key);wedges++;
       if(v<u&&adj[u].includes(w))tri++;
     }
   }
   for(let a=0;a<l;a++)for(let b=a+1;b<l;b++)for(let c=b+1;c<l;c++)
     if(es.has(a*l+b)&&es.has(a*l+c)&&es.has(b*l+c))expected+=p===2?((labels[a]*labels[b]+labels[a]*labels[c]+labels[b]*labels[c])%2===0?p:0):1;
   check(tri===expected);triangles+=tri;cases++;
 }
 for(const p of [2,3,5,7,11,13,17,19,23,29,31]){
   for(let l=1;l<=Math.min(5,p);l++){
     const labels=Array.from({length:l},(_,i)=>i),all=[];
     for(let a=0;a<l;a++)for(let b=a+1;b<l;b++)all.push([a,b]);
     for(let mask=0;mask<2**all.length;mask++)graph(p,labels,all.filter((_,i)=>(mask>>i)&1));
   }
   for(let l=1;l<=p;l++)for(let k=0;k<l;k+=2){
     const edges=[];
     for(let a=0;a<l;a++)for(let b=a+1;b<l;b++)if(Math.min(b-a,l-b+a)<=k/2)edges.push([a,b]);
     graph(p,Array.from({length:l},(_,i)=>(i*2+1)%p).map((v,i)=>p===2?i:v),edges);
   }
 }
 for(let c=4n;c<=1000n;c++)for(const parity of [0n,1n]){
   let d=c+5n;if(d%2n!==parity)d++;
   let k=(c+3n)**2n+2n;if(k%2n)k++;
   const Q=k+d,S=new Set();
   for(let delta of [0n,1n])for(let i=3n;i<=6n;i++){
     let D=d-delta,e=2n*c+i-D,l=k+e,N=(Q-delta)*l;
     check(l<=Q&&e>=1n&&k%2n===0n);
     if(delta===1n)check(e>=2n&&e<=D+1n);
     else check(l<Q-1n);
     check(N>=(k+c+1n)**2n&&N<(k+c+3n)**2n&&!S.has(N.toString()));
     S.add(N.toString());bandChecks++;
   }
   check(S.size===8);
 }
 return {cases,degrees,wedges,triangles,bandChecks};
}
console.log(JSON.stringify(audit(),null,2));
