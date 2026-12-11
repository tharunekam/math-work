function experiment(){
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], bar=a=>[a[0],-a[1]], N=a=>a[0]*a[0]+a[1]*a[1], gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a}, ck=(b,s)=>{if(!b)throw Error(s)}, prime=n=>{if(n<2n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true}, bit=(t,i)=>(t>>i)&1, parity=t=>{let v=0;while(t){v^=1;t&=t-1}return v};
 const contexts=[[[1n,2n],[3n,2n]],[[1n,4n],[5n,2n]]], used=new Set(contexts.flat().map(N)), varrows=[];
 for(let j=0;j<2;j++){let got=0;const [u,w]=contexts[j];for(let a=1n;a<301n&&got<4;a+=2n)for(let b=2n;b<2000n&&got<4;b+=2n){const p=[a,b], v0=mul(add([2n*a,-2n*b],mul([-u[0],-u[1]],p)),bar(w)), den=N(w);if(v0.some(x=>x%den!==0n))continue;const v=v0.map(x=>x/den), pn=N(p),vn=N(v);if(pn===vn||used.has(pn)||used.has(vn)||!prime(pn)||!prime(vn))continue;ck(N(add(mul(u,p),mul(w,v)))===4n*pn,"identity");used.add(pn);used.add(vn);varrows.push({p,v,j});got++}ck(got===4,"row search")}
 const results=[],str=o=>JSON.parse(JSON.stringify(o,(_,v)=>typeof v==="bigint"?v.toString():v));
 for(const L of [4,6,8])for(const control of [false,true]){
 const selected=[...varrows.filter(r=>r.j===0).slice(0,L/2),...varrows.filter(r=>r.j===1).slice(0,L/2)], rows=selected.map((r,i)=>({p:r.p,v:control&&i%2===0?bar(r.v):r.v,j:r.j})).concat(contexts.map(([p,v],j)=>({p,v,j}))), used2=new Set(rows.flatMap(r=>[N(r.p),N(r.v)]));
 let candidate=1009n;function next(){while(true){let p=candidate;candidate+=4n;if(used2.has(p)||!prime(p))continue;for(let a=1n;a*a<=p;a+=2n)for(let b=2n;a*a+b*b<=p;b+=2n)if(a*a+b*b===p){used2.add(p);return [a,b]}}}
 for(const r of rows)r.w=next();const tail=[next(),next(),next()];const Q=rows.reduce((q,r)=>q*N(r.p)*N(r.v)*N(r.w),tail.reduce((q,z)=>q*N(z),1n));
 function pt(t,a){let z=[1n,0n];for(let i=0;i<rows.length;i++){for(const [k,f] of [rows[i].p,rows[i].v,rows[i].w].entries())z=mul(z,k===bit(t,i)?[N(f),0n]:parity(a&(k+1))?bar(f):f)}for(let k=0;k<3;k++)z=mul(z,parity(a&(k+1))?bar(tail[k]):tail[k]);return z}
 const types=[[],[]];for(let t=0;t<(1<<(L+2));t++){let a=parity(t&((1<<L)-1)),b=parity(t>>L);if(a===b)types[a].push(t)}
 const clouds=types.map(ts=>ts.flatMap(t=>[0,1,2,3].map(a=>pt(t,a)))), n=clouds[0].length;
 ck(clouds[1].length===n,"balanced");const coords=clouds.flatMap((zs,c)=>zs.map(z=>{ck(z[0]%2n!==0n&&z[1]%2n===0n,"integral");return [(BigInt(1-2*c)*z[0]-1n)/2n,BigInt(1-2*c)*z[1]/2n].join(",")}));
 ck(new Set(coords).size===2*n,"disjoint");
 const dist=(z,w)=>{let d=N(add(z,w));ck(d>0n&&d%4n===0n,"distance");return d/4n};
 const K=new Set(), reverse=Array.from({length:n},()=>new Set());let minA=n,G=0n;
 for(const z of clouds[0]){let local=new Set();for(let i=0;i<n;i++){let d=dist(z,clouds[1][i]);local.add(d);reverse[i].add(d);K.add(d);if(G!==1n)G=gcd(G,d)}minA=Math.min(minA,local.size)}
 const maps=types.map((ts,k)=>new Map(ts.map((t,i)=>[t,clouds[k][4*i]]))), labels=[new Map(),new Map()], pins=[new Map(),new Map()];let edges=0;
 for(const t of types[0])for(let i=0;i<L;i++){let j=rows[i].j,k=L+j;if(bit(t,i)!==bit(t,k))continue;let s=t^(1<<i)^(1<<k),d=dist(maps[0].get(t),maps[1].get(s));ck(K.has(d),"attained");edges++;if(!control){let f=Q*N(rows[i].p);for(let h=0;h<rows.length;h++)if(h!==i&&h!==k)f*=N(bit(t,h)?rows[h].v:rows[h].p);ck(f===d,"residual")}labels[j].set(d,(labels[j].get(d)||0)+1);for(const [c,v] of [[0,t],[1,s]]){if(!pins[c].has(v))pins[c].set(v,new Map());const m=pins[c].get(v);m.set(d,(m.get(d)||0)+1)}}
 const actualSelected=new Set(labels.flatMap(m=>[...m.keys()])), radius=clouds.flat().reduce((r,z)=>N(z)>r?N(z):r,0n);
 const maxPins=pins.map(m=>Math.max(...[...m.values()].flatMap(x=>[...x.values()]))), pinMultiplicity=pins.map(m=>[...m.values()].filter(x=>Math.max(...x.values())>=2).length);
 if(!control){ck(labels.every(m=>m.size===2**L-2**(L/2)),"selected count");ck(actualSelected.size===labels[0].size+labels[1].size,"disjoint contexts");ck(edges===L*2**(L-1),"selected edges")}
 ck(radius<Q**4n,"subperiod");results.push(str({L,control,n,rows,tail,Q,radius,gcd:G,palette:K.size,minA,minB:Math.min(...reverse.map(s=>s.size)),edges,selectedByContext:labels.map(m=>m.size),selectedPalette:actualSelected.size,maxPins,pinMultiplicity,completeEdges:n*n}))
 }
 return results;
}
console.log(JSON.stringify(experiment(),null,2));
