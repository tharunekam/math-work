function adaptive(input){
 const mod=(x,p)=>(x%p+p)%p,N=(a,b=[0,0])=>{let x=a[0]-b[0],y=a[1]-b[1];return x*x-x*y+y*y;},rot=([x,y])=>[x-y,x],orbit=a=>{let o=[],v=a;for(let i=0;i<6;i++){o.push(v);v=rot(v)}return o},cmp=(a,b)=>a[0]-b[0]||a[1]-b[1],key=a=>a.join(','),rep=a=>orbit(a).sort(cmp)[0],gcd=(a,b)=>b?gcd(b,a%b):a;
 let seed=72032451;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296},ri=n=>Math.floor(rand()*n);
 function local(p,roots,q){
  let u=mod(1+roots[0],p),tag=new Array(p).fill(-1),groups=[];for(let x=1;x<p;x++)if(tag[x]<0){let g=[],z=x;do{tag[z]=groups.length;g.push(z);z=mod(z*u,p)}while(z!==x);groups.push(g)}
  tag[0]=groups.length;return {p,roots,q:q/6,tag,groups};
 }
 // Return explicit exact filling of S,T with nonzero cosets only, or null.
 function fitOne(chosen,idx,l){
  let g=l.groups.length,h=g+1,parent=new Int32Array(2*h);for(let i=0;i<parent.length;i++)parent[i]=i;
  const find=i=>{while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i]}return i},join=(i,j)=>{parent[find(i)]=find(j)};
  let used=new Set;for(let a of chosen){let [u,v]=a.tags[idx];used.add(u);used.add(h+v);join(u,h+v)}
  let comps=new Map;for(let i of used){let j=find(i);if(!comps.has(j))comps.set(j,[[],[]]);comps.get(j)[+(i>=h)].push(i%h)}
  let C=[...comps.values()],U=[[],[]];for(let t=0;t<2;t++)for(let i=0;i<g;i++)if(!used.has(t*h+i))U[t].push(i);
  let dp=new Map([[0,0n]]),base=l.q+1;
  for(let j=0;j<C.length;j++){let [x,y]=C[j],next=new Map;for(let [v,bits] of dp){let a=Math.floor(v/base),b=v%base;if(!x.includes(g)&&a+x.length<=l.q)next.set((a+x.length)*base+b,bits|(1n<<BigInt(j)));if(!y.includes(g)&&b+y.length<=l.q)next.set(a*base+b+y.length,bits)}dp=next;if(dp.size===0)return null}
  for(let [v,bits] of dp){let a=Math.floor(v/base),b=v%base;if(a+U[0].length<l.q||b+U[1].length<l.q)continue;let sets=[[],[]];for(let j=0;j<C.length;j++){let t=(bits&(1n<<BigInt(j)))?0:1;sets[t].push(...C[j][t])}for(let t=0;t<2;t++){sets[t].push(...U[t].slice(0,l.q-sets[t].length));if(sets[t].length!==l.q||sets[t].includes(g))throw Error("bad fill")}
   return sets.map(a=>a.flatMap(x=>l.groups[x]).sort((a,b)=>a-b))
  }return null
 }
 let rows=[];
 for(let row of input.rows){
  let {n,si,ps,qs,roots,P}=row,k=n/6,LIM=row.actualR2,locals=ps.map((p,i)=>local(p,roots[i],qs[i]));
  let pool=[],h=Math.ceil(2*Math.sqrt(LIM/3));for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++)if((x||y)&&N([x,y])<=LIM&&cmp([x,y],rep([x,y]))===0)pool.push({a:[x,y],o:orbit([x,y]),tags:locals.map(l=>l.roots.map(r=>l.tag[mod(x+r*y,l.p)]))});
  let ids=new Map(pool.map((x,i)=>[key(x.a),i])),get=X=>[...new Set(X.map(x=>ids.get(key(rep(x)))))];let a=get(row.A),b=get(row.B);if(a.length!==k||b.length!==k)throw Error("init");
  let pairCache=new Map;function labels(i,j){let lo=Math.min(i,j),hi=Math.max(i,j),key=lo*pool.length+hi;if(!pairCache.has(key))pairCache.set(key,[...new Set(pool[hi].o.map(x=>N(pool[lo].a,x)))]);return pairCache.get(key)}
  function pal(a,b){let s=new Set;for(let i of a)for(let j of b)for(let L of labels(i,j))s.add(L);return s}
  function fit(a,b){let chosen=a.concat(b).map(i=>pool[i]),S=[];for(let i=0;i<locals.length;i++){let f=fitOne(chosen,i,locals[i]);if(!f)return null;S.push(f)}return S}
  let sets=fit(a,b);if(!sets)throw Error("initial fit");let K=pal(a,b).size;if(K!==row.K)throw Error("initial palette");
  let accept=0,tries=0,rejectFit=0,two=0;
  for(let t=0;t<12000;t++){
    let aa=a.slice(),bb=b.slice(),j=ri(k),l=ri(k),r=rand(),u=ri(pool.length),v=ri(pool.length);
    if(r<0.23){[aa[j],bb[l]]=[bb[l],aa[j]]}
    else if(r<0.69){if(aa.includes(u)||bb.includes(u))continue;if(rand()<0.5)aa[j]=u;else bb[l]=u}
    else{if(u===v||aa.includes(u)||bb.includes(u)||aa.includes(v)||bb.includes(v))continue;aa[j]=u;bb[l]=v}
    let D=pal(aa,bb);if(D.size>=K)continue;tries++;if([...D].reduce(gcd,0)!==1||!ps.every(p=>[...D].some(L=>L%p===0)))continue;
    let f=fit(aa,bb);if(!f){rejectFit++;continue}a=aa;b=bb;sets=f;K=D.size;accept++;if(r>=0.69)two++;
  }
  let A=a.flatMap(i=>pool[i].o),B=b.flatMap(i=>pool[i].o),D=pal(a,b);
  rows.push({si,n,ps,qs,roots,P,sets,A,B,K,previousK:row.K,initialK:row.initialK,actualR2:Math.max(...A.concat(B).map(x=>N(x))),radiusCap2:LIM,poolOrbits:pool.length,accept,tries,rejectFit,two,palette:[...D].sort((a,b)=>a-b)})
 }
 return {kind:"RESEARCH_ONLY",seed:72032451,rows}
}
console.log(JSON.stringify(adaptive(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
