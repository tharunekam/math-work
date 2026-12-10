function replay(data){
 const assert=(q,m)=>{if(!q)throw Error(m)},norm=(x,y)=>x*x+y*y;
 function product(z,w){const [x,y]=z,[a,b]=w;return [(x+y)*(a+b)-x*b-y*a-2n*y*b,x*b+y*a]}
 // Independent binomial expansion of complex integer powers.
 function power([x,y],k){let re=0n,im=0n,choose=1n;for(let j=0;j<=k;j++){const v=choose*x**BigInt(k-j)*y**BigInt(j);if(j%2===0)re+=(j%4===0?v:-v);else im+=(j%4===1?v:-v);if(j<k)choose=choose*BigInt(k-j)/BigInt(j+1)}return [re,im]}
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 let pairs=0,checks=0,rows=0,collisionRows=0,primitive=0;
 for(const c of data){
 const A=c.base.map(z=>z.map(BigInt)),ds=c.deltas.map(z=>z.map(BigInt)),ps=ds.map(z=>norm(...z)),indices=Array.from({length:c.m},(_,i)=>{const z=[];for(let k=c.levels.length-1;k>=0;k--){z.unshift(i%(c.levels[k]+1));i=Math.floor(i/(c.levels[k]+1))}return z});
 const coords=indices.map(w=>A.map(a=>w.reduce((z,k,i)=>product(product(z,power(ds[i],k)),power([ds[i][0],-ds[i][1]],c.levels[i]-k)),a)));
 let all=new Set(),buckets=new Map(),G=0n,maxFiber=0,localCollision=0;
 for(let i=0;i<c.m;i++)for(let j=0;j<c.m;j++){
 const g=indices[i].map((v,k)=>Math.abs(v-indices[j][k])),key=g.join(","),B=buckets.get(key)||new Set();buckets.set(key,B);
 for(const [x,y] of coords[i]){
 const count=new Map();for(const [u,v] of coords[j]){
 const L=norm(x,y)+norm(u,v)+2n*(x*u+y*v);assert(L>0n,"nonpositive");all.add(L);B.add(L);G=gcd(G,L);count.set(L,(count.get(L)||0)+1);pairs++;
 for(let k=0;k<ps.length;k++){const q=ps[k]**BigInt(c.levels[k]-g[k]);assert(L%q===0n&&(!g[k]||L%(q*ps[k])!==0n),"gap");checks++}
 }
 if(i!==j){rows++;const f=Math.max(...count.values());assert(f<=2,"two-point bound");maxFiber=Math.max(maxFiber,f);if(f>1){localCollision++;collisionRows++}}
 }}
 assert(all.size===c.K&&String(G)===c.G&&maxFiber===c.maxFiber&&localCollision===c.nonInjective,"summary");
 for(const [g,k] of c.gapK)assert(buckets.get(g).size===k,"gap palette");
 if(G===1n)primitive++;
 }
 return {cases:data.length,pairs,checks,rows,collisionRows,primitive};
}
const data=JSON.parse(require('node:fs').readFileSync('multilevel.json','utf8'));
console.log(JSON.stringify(replay(data),null,2));
