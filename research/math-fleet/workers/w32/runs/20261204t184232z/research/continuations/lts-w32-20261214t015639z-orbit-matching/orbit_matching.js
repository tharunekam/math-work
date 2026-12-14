// Exact integer orbit matching and alternating-triplet color search.
const norm=([a,b])=>a*a-a*b+b*b;
const rot=([a,b])=>[a-b,a];
const orb=z=>{let t=z,o=[];for(let k=0;k<6;k++){o.push(t);t=rot(t)}return o};
const mod=(a,q)=>(a%q+q)%q;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d];
const gcd=(a,b)=>b?gcd(b,a%b):a;
const cmp=(a,b)=>a[0]-b[0]||a[1]-b[1];
const canonical=z=>orb(z).sort(cmp)[0];
const dist=(x,y)=>norm([x[0]-y[0],x[1]-y[1]]);
function hash(L){let h=14695981039346656037n;for(let l of L)for(let c of String(l)+'\n')h=((h^BigInt(c.charCodeAt(0)))*1099511628211n)&((1n<<64n)-1n);return h.toString(16).padStart(16,'0')}
function make(gs){
 let g=gs.reduce(mul,[1,0]),q=norm(g),m=(q-1)/6;
 let inv=0;while(mod(inv*g[1],q)!==1){if(++inv===q)throw Error('inverse')}
 let roots=[mod(-g[0]*inv,q),mod(g[0]*inv-1,q)];
 let ids=roots.map(r=>{let a=new Int32Array(q).fill(-1),n=0;for(let x=1;x<q;x++)if(a[x]<0){let y=x;for(let k=0;k<6;k++){if(a[y]>=0)throw Error('orbit');a[y]=n;y=mod(y*(1+r),q)}if(y!==x)throw Error('period');n++}if(n!==m)throw Error('count');return a});
 let R=Math.ceil(2*Math.sqrt(q)),Z=[];
 for(let a=-R;a<=R;a++)for(let b=-R;b<=R;b++){
 let z=[a,b],N=norm(z);if(!N||3*N>4*q||cmp(z,canonical(z)))continue;
 let [i,j]=roots.map((r,k)=>ids[k][mod(a+r*b,q)]);
 Z.push({z,N,i,j})
 }
 Z.sort((a,b)=>a.N-b.N||cmp(a.z,b.z));
 function match(cap){
 let rows=Array.from({length:m},()=>[]);for(let e of Z)if(e.N<=cap&&e.i>=0&&e.j>=0)rows[e.i].push(e);
 let M=new Array(m),size=0;
 function visit(i,seen){for(let e of rows[i])if(!seen[e.j]){seen[e.j]=1;if(!M[e.j]||visit(M[e.j].i,seen)){M[e.j]=e;return true}}return false}
 for(let i=0;i<m;i++)if(visit(i,new Uint8Array(m)))size++;
 return {size,M};
 }
 let hi=Math.floor(4*q/3),lo=0;if(match(hi).size!==m)throw Error('Hall');
 while(lo+1<hi){let t=(lo+hi)>>1;if(match(t).size===m)hi=t;else lo=t}
 let chosen=match(hi).M.map(e=>e.z).sort(cmp),control=Z.slice(0,m).map(e=>e.z).sort(cmp);
 for(let r of roots){let seen=new Set([0]);for(let z of chosen)for(let [a,b] of orb(z))seen.add(mod(a+r*b,q));if(seen.size!==q)throw Error('transversal')}
 return {gs,g,q,m,roots,cap:hi,previousMatching:match(hi-1).size,chosen,control};
}
function colors(Z){
 let m=Z.length, forced=new Set(),pairs=[],bundles=new Map(),O=Z.map(orb);
 function add(l,i,j,t){if(!bundles.has(l))bundles.set(l,[]);bundles.get(l).push([i,j,t])}
 for(let i=0;i<m;i++){forced.add(norm(Z[i]));forced.add(4*norm(Z[i]));for(let j=0;j<i;j++){
 let E=[...new Set([0,2,4].map(k=>dist(Z[i],O[j][k])))],D=[...new Set([1,3,5].map(k=>dist(Z[i],O[j][k])))];
 for(let l of E)add(l,i,j,0);for(let l of D)add(l,i,j,1);
 pairs.push({i,j,E,D})
 }}
 // Label can be excluded iff all parity equations in its bundle are consistent.
 let unavoidable=new Set(forced);
 for(let [l,C] of bundles){if(unavoidable.has(l))continue;let par=Array.from({length:m},(_,i)=>i),v=new Uint8Array(m);
 function find(i){if(par[i]===i)return [i,0];let [r,t]=find(par[i]);v[i]^=t;par[i]=r;return [r,v[i]]}
 for(let [i,j,t] of C){let [a,x]=find(i),[b,y]=find(j);if(a===b){if((x^y)!==t){unavoidable.add(l);break}}else{par[a]=b;v[a]=x^y^t}}
 }
 const adj=Array.from({length:m},()=>[]);for(let p of pairs){adj[p.i].push(p);adj[p.j].push(p)}
 let max=Math.max(...forced,...bundles.keys()),counts=new Int32Array(max+1),bits=new Uint8Array(m);
 function rebuild(){counts.fill(0);for(let l of forced)counts[l]++;for(let {i,j,E,D} of pairs)for(let l of bits[i]^bits[j]?E:D)counts[l]++}
 function K(){let k=0;for(let c of counts)if(c)k++;return k}
 function flip(i){let d=0;for(let p of adj[i]){let x=bits[p.i]^bits[p.j];for(let l of x?p.E:p.D)if(--counts[l]===0)d--;for(let l of x?p.D:p.E)if(counts[l]++===0)d++}bits[i]^=1;return d}
 rebuild();let base=K(),best=base,bestBits=Array.from(bits),exact=m<=15,visited=0;
 if(exact){for(let t=1;t<2**(m-1);t++){let i=1+31-Math.clz32(t&-t);flip(i);let k=K();if(k<best){best=k;bestBits=Array.from(bits)}}visited=2**(m-1)}
 else {for(let trial=0;trial<4;trial++){
 for(let i=0;i<m;i++)bits[i]=trial===0?0:trial===1?i%2:((Math.imul(i+1,2654435761+trial*2)>>> (trial+2))&1);
 rebuild();let k=K();for(let pass=0;pass<8;pass++){let change=false;for(let i=0;i<m;i++){let d=flip(i);if(d<0){k+=d;change=true}else flip(i)}if(!change)break}
 if(k!==K())throw Error('flip count');if(k<best){best=k;bestBits=Array.from(bits)}
 }}
 let A=[],B=[];for(let i=0;i<m;i++)for(let k=0;k<6;k++)((k%2)^bestBits[i]?B:A).push(O[i][k]);
 let L=new Set();for(let a of A)for(let b of B)L.add(dist(a,b));let ls=[...L].sort((a,b)=>a-b);
 if(ls.length!==best||ls[0]===0||unavoidable.size>best)throw Error('palette');
 return {base,best,unavoidable:unavoidable.size,allLabels:new Set([...forced,...bundles.keys()]).size,exact,visited,bits:bestBits,hash:hash(ls),gcd:ls.reduce(gcd),max:ls.at(-1),edges:A.length*B.length}
}
function run(){return [[[3,1],[4,1]],[[3,1],[5,2]],[[3,1],[6,1]],[[4,1],[5,2]],[[3,1],[4,1],[5,2]],[[3,1],[4,1],[6,1]],[[3,1],[4,1],[5,2],[6,1]]].slice(0,6).map(gs=>{let a=make(gs);return {...a,n:3*a.m,matched:colors(a.chosen),disk:colors(a.control)}})}

console.log(JSON.stringify(run()));
