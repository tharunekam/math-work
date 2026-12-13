function run(){
 const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b,key=x=>x.join(","),conj=([a,b])=>[a,-b],mod=(a,p)=>(a%p+p)%p,one=[1n,0n],zero=[0n,0n],I=[0n,1n];
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},uniq=xs=>[...new Map(xs.map(x=>[key(x),x])).values()];
 function inverse(a,p){let x=1n,b=mod(a,p),e=p-2n;while(e){if(e%2n)x=x*b%p;b=b*b%p;e/=2n}if(x*a%p!==1n)throw Error("inverse");return x}
 function divide(z,g){let t=mul(z,g),p=N(g);if(t[0]%p||t[1]%p)throw Error("not divisible");return t.map(x=>x/p)}
 function tree(X,gs){
   let hist=gs.map(()=>({nodes:0,maxBranch:0,full:0}));
   function go(Y,j){if(j===gs.length)return [0,0,Y.length];let g=gs[j],p=N(g),m=new Map();
    for(const y of Y){let r=mod(y[0]+g[0]*y[1],p),k=r.toString();if(!m.has(k))m.set(k,[]);m.get(k).push(divide(sub(y,[r,0n]),g))}
    const h=hist[j];h.nodes++;h.maxBranch=Math.max(h.maxBranch,m.size);h.full+=Number(BigInt(m.size)===p);let t=[...m.values()].map(z=>go(z,j+1));return [Number(BigInt(m.size)===p)+Math.max(...t.map(v=>v[0])),Number(m.size>8)+Math.max(...t.map(v=>v[1])),Math.max(...t.map(v=>v[2]))]}
   let [bad,wide,maxLeaf]=go(X,0);return {bad,wide,maxLeaf,nodes:hist.reduce((s,h)=>s+h.nodes,0),full:hist.reduce((s,h)=>s+h.full,0),maxBranch:Math.max(...hist.map(h=>h.maxBranch)),hist};
 }
 const pin=hs=>({minLabels:Math.min(...hs.map(h=>h.size)),maxLabels:Math.max(...hs.map(h=>h.size)),maxFiber:Math.max(...hs.map(h=>Math.max(...h.values()))),collisionPairs:hs.reduce((s,h)=>s+[...h.values()].reduce((v,m)=>v+m*(m-1)/2,0),0)});
 function build(as,target){
   const gs=as.map(a=>[BigInt(a),1n]),k=gs.length;let w=gs.reduce((x,g)=>mul(x,conj(g)),one),W=[w];
   for(const g of gs){w=mul(divide(w,g),g);W.push(w)}
   let A=[zero];for(let j=0;j<k;j++){let C=[zero,one,I,add(one,I)];if(j){let g=gs[j-1],v=1n;if(j>=2){let p=N(gs[j-2]);v=BigInt(target)*inverse(gs[j-2][0]+g[0],p)%p;if(2n*v>p)v-=p;let r=mod((g[0]+gs[j-2][0])*v,p);if(r!==BigInt(target))throw Error("effective residue");if(target===3){let s=new Set();for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++)s.add(mod(BigInt(a+3*b),p).toString());if(s.size!==9)throw Error("not separable")}}
   let hv=mul(conj(g),[v,0n]);C=[zero,one,hv,add(one,hv)]}A=uniq(A.flatMap(x=>C.map(c=>add(x,mul(c,W[j])))))}
   const B=A.map(x=>add(x,W[k])),n=A.length;if(n!==4**k||uniq(A.concat(B)).length!==2*n)throw Error("cardinality");
   let H=new Map(),V=new Set(),ha=[],hb=B.map(()=>new Map()),G=0n;const inc=(m,k)=>m.set(k,(m.get(k)||0)+1);
   for(const a of A){let h=new Map();for(let j=0;j<n;j++){let d=sub(a,B[j]),L=N(d),s=L.toString();G=gcd(G,L);V.add(key(d));inc(H,s);inc(h,s);inc(hb[j],s)}ha.push(h)}
   let hash=0n;for(const z of [...H.keys()].map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0))hash=(hash*1000003n+z+BigInt(H.get(z.toString())))%2305843009213693951n;
   let P=gs.reduce((x,g)=>x*N(g),1n),R2=A.concat(B).reduce((a,x)=>N(x)>a?N(x):a,0n);
   return {as,target,n,edges:n*n,K:H.size,V:V.size,gcd:G.toString(),P:P.toString(),R2:R2.toString(),subperiod:R2<P*P,pinsA:pin(ha),pinsB:pin(hb),treeA:tree(A,gs.slice().reverse()),treeB:tree(B,gs.slice().reverse()),hash:hash.toString()};
 }
 // Independent polynomial coefficients via successive convolution and Horner shift.
 function productPower(exps,k){let a=[1n];for(let i=0;i<k;i++){let b=Array(a.length+Math.max(...exps)).fill(0n);for(let j=0;j<a.length;j++)for(const e of exps)b[j+e]+=a[j];a=b}return a}
 let a=productPower([0,7,14],9),b=productPower([0,9],14),c=a.map((x,i)=>x-b[i]),d=[0n];
 for(let i=c.length-1;i>=0;i--){let e=Array(d.length+1).fill(0n);for(let j=0;j<d.length;j++){e[j]+=d[j];e[j+1]+=d[j]}e[0]+=c[i];d=e}
 d=d.slice(0,127);if(c.some((x,i)=>x!==c[126-i])||d.some(x=>x<0n)||d[0]!==3299n||d[119]!==9n||d.slice(120).some(x=>x!==0n))throw Error("coefficient certificate");
 let cases=[];for(const as of [[4,4,4,4],[4,4,4,4,4],[4,10,54],[4,10,54,1004],[4,10,54,1004,10006]])for(const target of [2,3])cases.push(build(as,target));
 return {coefficients:{original:c,shifted:d,positive:d.filter(x=>x>0n).length,nonzero_degree:119},cases};
}
function canonical(x){if(typeof x==="bigint")return x.toString();if(Array.isArray(x))return "["+x.map(canonical).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";return JSON.stringify(x)}
console.log(canonical(run()));
