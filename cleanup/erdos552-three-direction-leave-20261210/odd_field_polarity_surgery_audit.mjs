function audit(){
const out={fields:0,graphs:0,vertices:0,wedges:0,added:0,deleted:0,squareCases:0,oneDeletion:0,fullDegree:0};
for(const [p,ext] of [[7,1],[13,1],[19,1],[3,2],[5,2],[7,2]]){
const q=p**ext,m=x=>((x%p)+p)%p;let nu=1;while(Array.from({length:p},(_,x)=>m(x*x)).includes(nu))nu++;
const add=(x,y)=>ext===1?m(x+y):m(x%p+y%p)+p*m(Math.floor(x/p)+Math.floor(y/p));
const neg=x=>ext===1?m(-x):m(-(x%p))+p*m(-Math.floor(x/p));
const mul=(x,y)=>{if(ext===1)return m(x*y);const a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p);return m(a*c+nu*b*d)+p*m(a*d+b*c)};
const sq=x=>mul(x,x),check=(v,msg)=>{if(!v)throw Error(`${q}: ${msg}`)};
let w=0;while(w<q&&add(add(sq(w),neg(w)),1)!==0)w++;check(w<q,"root");
const seen=new Set(),pairs=[];
for(let x=1;x<q;x++)if(!seen.has(x)){let cyc=[],y=x;do{check(!seen.has(y),"orbit");seen.add(y);cyc.push(y);y=mul(y,w)}while(y!==x);check(cyc.length%2===0,"even orbit");for(let i=0;i<cyc.length;i+=2)pairs.push([cyc[i],cyc[i+1]])}
check(pairs.length*2===q-1,"pairs");
let pool=[];
if(ext===2){const squares=new Set(Array.from({length:q},(_,x)=>sq(x)));let alpha=1;while(squares.has(alpha))alpha++;pool=Array.from({length:p},(_,i)=>mul(alpha,i))}else pool=Array.from({length:q},(_,i)=>i);
const orbits=pool.filter(x=>x!==0&&x<neg(x)).map(x=>[x,neg(x)]);
out.fields++;
for(let r=0;r<=(ext===2?p:Math.min(q,7));r++){
const D=[...(r%2?[0]:[]),...orbits.slice(0,Math.floor(r/2)).flat()],ds=new Set(D),sum=new Set(D.flatMap(x=>D.map(y=>add(x,y))));
check(D.every(z=>ds.has(neg(z))),"symmetric");
const safe=pairs.filter(P=>P.every(x=>!sum.has(neg(sq(x)))));
if(ext===2||r===1)check(safe.length===pairs.length,"all labels safe");
check(2*safe.length>=q-1-4*Math.max(0,sum.size-1),"label bound");
let ks=Array.from({length:safe.length},(_,i)=>2*(i+1));
if(q>25)ks=[...new Set([2,4,2*safe.length])].filter(k=>k<=2*safe.length);
for(const k of ks){
const B=safe.slice(0,k/2).flat(),A=[0,...B],V=(k+1)*q,adj=Array.from({length:V},()=>new Set()),active=Array.from({length:V},(_,v)=>v>=q||!ds.has(v));
const edge=(u,v,insert)=>{check(u!==v&&active[u]&&active[v],"endpoints");check(adj[u].has(v)===!insert&&adj[v].has(u)===!insert,"edge operation");check(add(u%q,v%q)===mul(A[Math.floor(u/q)],A[Math.floor(v/q)]),"polarity");if(insert){adj[u].add(v);adj[v].add(u)}else{adj[u].delete(v);adj[v].delete(u)}};
for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let x=0;x<q;x++){let y=add(mul(A[i],A[j]),neg(x)),u=i*q+x,v=j*q+y;if(active[u]&&active[v])edge(u,v,true)}
for(let i=1;i<A.length;i++)for(const z of D){edge(i*q+neg(z),i*q+add(sq(A[i]),z),true);out.added++}
for(let i=1;i<A.length;i+=2)for(const z of D){edge(i*q+add(sq(A[i]),z),(i+1)*q+add(sq(A[i+1]),neg(z)),false);out.deleted++}
const marks=new Uint8Array(V*(V-1)/2);let n=0;
for(let v=0;v<V;v++)if(active[v]){n++;check(adj[v].size===k,"regularity");const N=[...adj[v]];for(let i=0;i<N.length;i++)for(let j=i+1;j<N.length;j++){let a=Math.min(N[i],N[j]),b=Math.max(N[i],N[j]),idx=b*(b-1)/2+a;check(marks[idx]===0,"four cycle");marks[idx]=1;out.wedges++}}
check(n===V-D.length,"order");out.vertices+=n;out.graphs++;if(ext===2)out.squareCases++;if(D.length===1)out.oneDeletion++;if(k===q-1)out.fullDegree++;
}
}
}return out}
console.log(JSON.stringify(audit(),null,2));
