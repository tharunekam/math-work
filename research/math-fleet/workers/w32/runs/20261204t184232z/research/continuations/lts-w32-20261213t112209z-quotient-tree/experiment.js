function experiment(){
 const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b, key=x=>x.join(","),conj=([a,b])=>[a,-b],mod=(a,p)=>(a%p+p)%p, one=[1n,0n],zero=[0n,0n],I=[0n,1n];
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a}, uniq=xs=>[...new Map(xs.map(x=>[key(x),x])).values()];
 function inv(a,p){let x=1n,b=mod(a,p),e=p-2n;while(e){if(e%2n)x=x*b%p;b=b*b%p;e/=2n}if(x*a%p!==1n)throw Error("inverse");return x}
 function divide(z,g){let t=mul(z,g),p=N(g);if(t[0]%p||t[1]%p)throw Error("not divisible");return t.map(x=>x/p)}
 function tree(X,gs){
   const hist=gs.map(()=>({nodes:0,maxBranch:0,full:0}));
   function go(Y,j){if(j===gs.length)return [0,0,Y.length];let g=gs[j],p=N(g),m=new Map();
    for(const y of Y){let r=mod(y[0]+g[0]*y[1],p),k=r.toString();if(!m.has(k))m.set(k,[]);m.get(k).push(divide(sub(y,[r,0n]),g))}
    const h=hist[j];h.nodes++;h.maxBranch=Math.max(h.maxBranch,m.size);h.full+=Number(BigInt(m.size)===p);let t=[...m.values()].map(z=>go(z,j+1));return [Number(BigInt(m.size)===p)+Math.max(...t.map(v=>v[0])),Number(m.size>8)+Math.max(...t.map(v=>v[1])),Math.max(...t.map(v=>v[2]))]}
   let [bad,wide,maxLeaf]=go(X,0);return {bad,wide,maxLeaf,nodes:hist.reduce((s,h)=>s+h.nodes,0),full:hist.reduce((s,h)=>s+h.full,0),maxBranch:Math.max(...hist.map(h=>h.maxBranch)),hist};
 }
 const pin=hs=>({minLabels:Math.min(...hs.map(h=>h.size)),maxLabels:Math.max(...hs.map(h=>h.size)),maxFiber:Math.max(...hs.map(h=>Math.max(...h.values()))),collisionPairs:hs.reduce((s,h)=>s+[...h.values()].reduce((v,m)=>v+m*(m-1)/2,0),0)});
 function build(as,mode){
   const gs=as.map(a=>[BigInt(a),1n]),k=gs.length;let w=gs.reduce((x,g)=>mul(x,conj(g)),one),W=[w];
   for(const g of gs){w=mul(divide(w,g),g);W.push(w)}
   let A=[zero];for(let j=0;j<k;j++){let C=[zero,one,I,add(one,I)];if(j&&mode!=="square"){let g=gs[j-1],v=mode==="delayed-i"?I:one;if(j>=2&&mode==="buffered"){let p=N(gs[j-2]),t=2n*inv(gs[j-2][0]+g[0],p)%p;if(2n*t>p)t-=p;v=[t,0n]}let hv=mul(conj(g),v);C=[zero,one,hv,add(one,hv)]}A=uniq(A.flatMap(x=>C.map(c=>add(x,mul(c,W[j])))))}
   const B=A.map(x=>add(x,W[k])),n=A.length;if(uniq(A.concat(B)).length!==2*n)throw Error("intersection");
   const H=new Map(),V=new Set(),ha=[],hb=B.map(()=>new Map());let G=0n;
   const inc=(m,k)=>m.set(k,(m.get(k)||0)+1);
   for(const a of A){let h=new Map();for(let j=0;j<n;j++){let d=sub(a,B[j]),L=N(d),s=L.toString();G=gcd(G,L);V.add(key(d));inc(H,s);inc(h,s);inc(hb[j],s)}ha.push(h)}
   let hash=0n;for(const z of [...H.keys()].map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0))hash=(hash*1000003n+z+BigInt(H.get(z.toString())))%2305843009213693951n;
   let P=gs.reduce((x,g)=>x*N(g),1n),R2=A.concat(B).reduce((a,x)=>N(x)>a?N(x):a,0n),side=Math.ceil(Math.sqrt(2*n)),L=[],M=[],D=new Set();
   for(let x=0;x<side;x++)for(let y=0;y<side;y++)((x+y)%2?M:L).push([x,y]);
   for(const a of L.slice(0,n))for(const b of M.slice(0,n))D.add((a[0]-b[0])**2+(a[1]-b[1])**2);
   return {as,mode,raw:4**k,n,edges:n*n,K:H.size,V:V.size,gcd:G.toString(),P:P.toString(),R2:R2.toString(),subperiod:R2<P*P,pinsA:pin(ha),pinsB:pin(hb),treeA:tree(A,gs.slice().reverse()),treeB:tree(B,gs.slice().reverse()),checkerboard:D.size,hash:hash.toString()};
 }
 let cases=[];for(const as of [[2,2,2],[2,2,2,2],[2,2,2,2,2],[4,4,4,4],[4,4,4,4,4],[2,4,10,54],[2,2,4,10,54]])for(const m of ["square","delayed","delayed-i","buffered"])cases.push(build(as,m));return cases;
}
console.log(JSON.stringify(experiment()));
