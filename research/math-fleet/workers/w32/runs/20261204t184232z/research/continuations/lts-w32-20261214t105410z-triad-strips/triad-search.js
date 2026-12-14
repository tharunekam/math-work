function search(input){
 const mod=(x,p)=>(x%p+p)%p,N=([x,y],[u,v]=[0,0])=>(x-u)**2-(x-u)*(y-v)+(y-v)**2, rot=([x,y])=>[-y,x-y], cmp=(a,b)=>a[0]-b[0]||a[1]-b[1], key=a=>a.join(","), orb=a=>[a,rot(a),rot(rot(a))], rep=a=>orb(a).sort(cmp)[0], gcd=(a,b)=>b?gcd(b,a%b):a;
 let state=1029443123;const rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296},ri=n=>Math.floor(rand()*n);
 function local(p,roots,q){let u=mod(1+roots[0],p),tag=Array(p).fill(-1),groups=[];for(let x=1;x<p;x++)if(tag[x]<0){let g=[],z=x;do{tag[z]=groups.length;g.push(z);z=mod(z*u,p)}while(z!==x);groups.push(g)}tag[0]=groups.length;return{p,roots,q:q/6,tag,groups};}
 function fitOne(chosen,idx,l){
 let g=l.groups.length,h=g+1,adj=Array.from({length:2*h},()=>[]);for(let a of chosen){let [u,v]=a.tags[idx];adj[u].push(h+v);adj[h+v].push(u)}
 let used=new Set(),C=[],isolated=[[],[]];for(let i=0;i<2*h;i++){if(!adj[i].length){if(i%h!==g)isolated[+(i>=h)].push(i%h);continue}if(used.has(i))continue;let c=[[],[]],q=[i];used.add(i);for(let j of q){c[+(j>=h)].push(j%h);for(let k of adj[j])if(!used.has(k)){used.add(k);q.push(k)}}C.push(c)}
 let dp=new Map([[0,0n]]),base=l.q+1;for(let j=0;j<C.length;j++){let [x,y]=C[j],next=new Map;for(let [v,bits] of dp){let a=Math.floor(v/base),b=v%base;if(!x.includes(g)&&a+x.length<=l.q)next.set((a+x.length)*base+b,bits|(1n<<BigInt(j)));if(!y.includes(g)&&b+y.length<=l.q)next.set(a*base+b+y.length,bits)}dp=next;if(!dp.size)return null}
 for(let [v,bits] of dp){let a=Math.floor(v/base),b=v%base;if(a+isolated[0].length<l.q||b+isolated[1].length<l.q)continue;let sets=[[],[]];for(let j=0;j<C.length;j++){let t=(bits&(1n<<BigInt(j)))?0:1;sets[t].push(...C[j][t])}for(let t=0;t<2;t++)sets[t].push(...isolated[t].slice(0,l.q-sets[t].length));return sets.map(a=>a.flatMap(x=>l.groups[x]).sort((a,b)=>a-b))}return null;
 }
 let rows=[];for(let row of input.rows){let {n,si,ps,qs,roots,P}=row,k=n/3,LIM=row.actualR2,locals=ps.map((p,i)=>local(p,roots[i],qs[i])),pool=[],h=Math.ceil(2*Math.sqrt(LIM/3));for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++)if((x||y)&&N([x,y])<=LIM&&cmp([x,y],rep([x,y]))===0)pool.push({a:[x,y],o:orb([x,y]),tags:locals.map(l=>l.roots.map(r=>l.tag[mod(x+r*y,l.p)]))});
 let ids=new Map(pool.map((x,i)=>[key(x.a),i])),get=X=>[...new Set(X.map(x=>ids.get(key(rep(x)))))];let a=get(row.A),b=get(row.B);if(a.length!==k||b.length!==k)throw Error("init");
 let cache=new Map();function labels(i,j){let lo=Math.min(i,j),hi=Math.max(i,j),id=lo*pool.length+hi;if(!cache.has(id))cache.set(id,[...new Set(pool[hi].o.map(x=>N(pool[lo].a,x)))]);return cache.get(id)}
 function pal(a,b){let s=new Set;for(let i of a)for(let j of b)for(let L of labels(i,j))s.add(L);return s}
 function fit(a,b){let chosen=a.concat(b).map(i=>pool[i]),S=[];for(let i=0;i<locals.length;i++){let f=fitOne(chosen,i,locals[i]);if(!f)return null;S.push(f)}return S}
 let sets=fit(a,b),K=pal(a,b).size;if(!sets||K!==row.K)throw Error("initial fit/palette");let best={a:a.slice(),b:b.slice(),sets,K},accept=0,uphill=0,tries=0;
 for(let t=0;t<18000;t++){if(t%3000===0){a=best.a.slice();b=best.b.slice();sets=best.sets;K=best.K}
 let aa=a.slice(),bb=b.slice(),j=ri(k),l=ri(k),r=rand(),u=ri(pool.length),v=ri(pool.length);
 if(r<0.35){[aa[j],bb[l]]=[bb[l],aa[j]]}else if(r<0.85){if(aa.includes(u)||bb.includes(u))continue;if(rand()<0.5)aa[j]=u;else bb[l]=u}else{if(u===v||aa.includes(u)||bb.includes(u)||aa.includes(v)||bb.includes(v))continue;aa[j]=u;bb[l]=v}
 let D=pal(aa,bb),d=D.size-K,T=0.9*(1-(t%3000)/3000);if(d>0&&rand()>=Math.exp(-d/T))continue;if([...D].reduce(gcd,0)!==1||!ps.every(p=>[...D].some(L=>L%p===0)))continue;tries++;let f=fit(aa,bb);if(!f)continue;if(d>0)uphill++;a=aa;b=bb;sets=f;K=D.size;accept++;if(K<best.K)best={a:a.slice(),b:b.slice(),sets,K};
 }
 a=best.a;b=best.b;let A=a.flatMap(i=>pool[i].o),B=b.flatMap(i=>pool[i].o),D=pal(a,b);rows.push({si,n,ps,qs,roots,P,sets:best.sets,A,B,K:best.K,previousK:row.K,actualR2:Math.max(...A.concat(B).map(x=>N(x))),radiusCap2:LIM,poolOrbits:pool.length,accept,uphill,tries,palette:[...D].sort((a,b)=>a-b)});
 }return {kind:"RESEARCH_ONLY",seed:1029443123,rows}
}
console.log(JSON.stringify(search(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
