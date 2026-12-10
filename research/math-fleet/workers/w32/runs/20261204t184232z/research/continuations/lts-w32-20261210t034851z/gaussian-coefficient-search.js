function search(){
const add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b,key=a=>a.join(","),div=([x,y],[a,b])=>(x*a+y*b)%(a*a+b*b)===0n&&(y*a-x*b)%(a*a+b*b)===0n,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},assert=(v,m)=>{if(!v)throw Error(m)};
const gauss=p=>{for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("split")};
let seed=98324;const rnd=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*m)};
let results=[];
for(let ps of [[5,13,17,29,37,41],[5,13,17,29,37,41,53,61],[5,13,17,29,37,41,53,61,73,89],[13,17,29,37,101,109,401,409],[13,17,29,37,101,109,401,409,1601,1609]]){
 const b=ps.length/2,gs=ps.map(gauss),q=ps.reduce((a,p)=>a*BigInt(p),1n),G=gs.reduce(mul,[1n,0n]),h=gs.map((g,i)=>gs.reduce((a,c,j)=>i===j?a:mul(a,c),[1n,0n]));
 const pools=gs.map((g,i)=>{let a=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++){let c=[BigInt(x),BigInt(y)];if(N(c)>0n&&N(c)<=5n&&!div(c,g))a.push({c,v:mul(h[i],c)})}return a});
 // Restrict initial block choices to small local differences, leaving all units available in later search.
 let blockPools=[];for(let j=0;j<b;j++){let l=[];for(let i=0;i<pools[2*j].length;i++)for(let k=0;k<pools[2*j+1].length;k++){let a=pools[2*j][i].v,z=pools[2*j+1][k].v,d=N([a[0]-z[0],a[1]-z[1]]);l.push({i,k,d})}l.sort((x,y)=>x.d<y.d?-1:x.d>y.d?1:0);blockPools.push(l.slice(0,Math.min(80,l.length)))}
 function points(c){let A=[[0n,0n]];for(let j=0;j<b;j++){let a=pools[2*j][c[2*j]].v,d=pools[2*j+1][c[2*j+1]].v;A=A.flatMap(v=>[add(v,a),add(v,d)])}return A}
 function score(c){let A=points(c),cap=A.reduce((m,a)=>N(a)>m?N(a):m,0n);if(4n*cap>=q)return null;let V=[[0n,0n]];for(let j=0;j<b;j++){let a=pools[2*j][c[2*j]].v,d=pools[2*j+1][c[2*j+1]].v,Vj=[add(a,a),add(a,d),add(d,d)];V=V.flatMap(v=>Vj.map(z=>add(v,z)))}let D=new Set(V.map(N));return {K:D.size,cap}}
 let best=null,base=null,eligible=0,accepted=0,proposals=0,initial=null;
 const better=(s,t)=>!t||s.K<t.K||s.K===t.K&&s.cap<t.cap;
 for(let t=0;t<3000;t++){let c=blockPools.flatMap(l=>{let x=l[rnd(l.length)];return [x.i,x.k]});let s=score(c);proposals++;if(!s)continue;eligible++;if(!base||s.cap<base.cap)base={...s,c};if(better(s,best))best={...s,c}}
 if(!best){results.push({ps,b,proposals,eligible,reason:"no radius-feasible candidate"});continue}
 initial=best;
 for(let t=0;t<8000;t++){let c=best.c.slice(),j=rnd(ps.length);c[j]=rnd(pools[j].length);if(t%3===0){let k=rnd(ps.length);c[k]=rnd(pools[k].length)}if(t%11===0){let k=rnd(b);let x=blockPools[k][rnd(blockPools[k].length)];c[2*k]=x.i;c[2*k+1]=x.k}let s=score(c);proposals++;if(!s)continue;eligible++;if(better(s,best)){best={...s,c};accepted++}}
 function audit(c){let A=points(c),S=new Set(A.map(key)),D=new Map(),V=new Set(),g=0n,clean=0;assert(S.size===A.length&&A.every(z=>!S.has(key([-z[0],-z[1]]))),"disjoint");for(let i=0;i<A.length;i++)for(let j=0;j<gs.length;j++){let type=(i>>(b-1-Math.floor(j/2)))&1;assert(div(A[i],gs[j])!==(type===j%2),"type")}
 for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){let z=add(A[i],A[j]),L=N(z);if(!D.has(L))D.set(L,new Set());D.get(L).add(key(z));V.add(key(z));g=gcd(g,L)}
 let normOnly=[...D].filter(([L,V])=>V.size>1).map(([L,V])=>({L:String(L),vectors:[...V]}));return {n:A.length,K:D.size,V:V.size,primitive:String(g),maxNorm:String(A.reduce((m,a)=>N(a)>m?N(a):m,0n)),normOnly,coords:A.map(z=>z.map(String)),coeffs:c.map((x,j)=>pools[j][x].c.map(String))}
 }
 let a=audit(best.c),c=audit(base.c),i=audit(initial.c);assert(a.K===best.K&&a.V===3**b&&c.V===3**b,"actual count");results.push({ps,b,q:String(q),mass:ps.reduce((s,p)=>s+Math.log(p)/p,0),proposals,eligible,accepted,base:c,initial:i,best:a});
}
return results
}
console.log(JSON.stringify(search(),null,2));
