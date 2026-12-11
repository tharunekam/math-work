function buildCoupledCases(){
 const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
 function rows1(count){const used=new Set(),rows=[];for(let a=1;a<201&&rows.length<count;a+=2)for(let b=2;b<202&&rows.length<count;b+=2){let p=a*a+b*b,q=a*a+9*b*b;if(p!==q&&!used.has(p)&&!used.has(q)&&prime(p)&&prime(q)){rows.push({P:[a,b],V:[a,-3*b]});used.add(p);used.add(q)}}if(rows.length<count)throw Error("g1 search");return rows;}
 function rows2(count){const used=new Set([5,13,17,29]),rows=[];for(let t=1;t<101&&rows.length<count;t+=2)for(let b=2;b<4000&&rows.length<count;b+=2){let p=169*t*t+b*b,q=t*t+(8*t+b)**2;if(p!==q&&!used.has(p)&&!used.has(q)&&prime(p)&&prime(q)){rows.push({P:[13*t,b],V:[-t,-8*t-b]});used.add(p);used.add(q)}}if(rows.length<count)throw Error("g2 search");return rows;}
 const out=[];for(const g of [1,2]){const lens=g===1?[4,6,8]:[3,5,7],rs=g===1?rows1(8):rows2(7);for(const L of lens)for(const control of [false,true]){let group=rs.slice(0,L).map((r,i)=>({P:r.P,V:control&&i%2===0?[r.V[0],-r.V[1]]:r.V}));let groups=[group];if(g===2)groups.push([{P:[1,2],V:[3,2]},{P:[1,4],V:[5,2]}]);out.push({name:`coupled-g${g}-L${L}-${control?"control":"exact"}`,g,L,control,groups})}}
 return out;
}
function evaluateCoupled(input){
 const {name,g,L,control,groups}=input,assert=(b,m)=>{if(!b)throw Error(m||"assert")};const N=z=>z[0]*z[0]+z[1]*z[1],prod=xs=>xs.reduce((a,b)=>a*b,1n),mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]],bar=z=>[z[0],-z[1]],add=(z,w)=>[z[0]+w[0],z[1]+w[1]];
 const rows=[],idx=[],used=new Set();for(const G of groups){const I=[];for(const r of G){const P=r.P.map(BigInt),V=r.V.map(BigInt),p=N(P),q=N(V);assert(p!==q&&!used.has(Number(p))&&!used.has(Number(q)),"distinct");used.add(Number(p));used.add(Number(q));I.push(rows.length);rows.push({P,V,p,q})}idx.push(I)}
 function next(){for(let p=1009;;p+=4){if(used.has(p))continue;let pr=true;for(let i=2;i*i<=p;i++)if(p%i===0){pr=false;break}if(!pr)continue;for(let a=1;a*a<=p;a+=2){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p&&b%2===0){used.add(p);return [BigInt(a),BigInt(b)]}}}}
 for(const r of rows)r.W=next();const tail=[next(),next(),next()];const Q=prod(rows.flatMap(r=>[r.p,r.q,N(r.W)]).concat(tail.map(N)));
 const bit=(t,i)=>(t>>i)&1,pop=t=>{let s=0;while(t){s+=t&1;t>>>=1}return s},par=(t,I)=>I.reduce((s,i)=>s^bit(t,i),0);
 const typesA=[],typesB=[];for(let t=0;t<2**rows.length;t++){if(idx.every(I=>par(t,I)===0))typesA.push(t);if(idx.every(I=>par(t,I)===1))typesB.push(t)}
 const M=typesA.length,n=4*M;assert(typesB.length===M);
 function point(t,a){let z=[1n,0n];for(let i=0;i<rows.length;i++){const r=rows[i],v=bit(t,i),w=[r.P,r.V,r.W];for(let j=0;j<3;j++){let f=w[j];if(j===v)f=[N(f),0n];else if(pop(a&(j+1))%2)f=bar(f);z=mul(z,f)}}for(let j=0;j<3;j++){let f=tail[j];if(pop(a&(j+1))%2)f=bar(f);z=mul(z,f)}return z}
 const A=typesA.flatMap(t=>[0,1,2,3].map(a=>point(t,a))),B=typesB.flatMap(t=>[0,1,2,3].map(a=>point(t,a)));
 const coords=A.map(z=>[(z[0]-1n)/2n,z[1]/2n]).concat(B.map(z=>[(-z[0]-1n)/2n,-z[1]/2n]));assert(A.concat(B).every(z=>z[0]%2n!==0n&&z[1]%2n===0n)&&new Set(coords.map(z=>z.join(","))).size===2*n,"coordinate disjointness");
 const D=(z,w)=>{let d=N(add(z,w));assert(d%4n===0n&&d>0n);return d/4n},GCD=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a};let G=0n;const K=new Set(),pb=Array.from({length:n},()=>new Set());let minA=n,minB=n;
 for(const a of A){const pa=new Set();for(let j=0;j<n;j++){const d=D(a,B[j]);pa.add(d);pb[j].add(d);K.add(d);if(G!==1n)G=GCD(G,d)}minA=Math.min(minA,pa.size)}for(const p of pb)minB=Math.min(minB,p.size);
 const radius=A.concat(B).reduce((m,z)=>N(z)>m?N(z):m,0n);assert(radius<Q**4n);
 const aMap=new Map(typesA.map((t,i)=>[t,A[4*i]])),bMap=new Map(typesB.map((t,i)=>[t,B[4*i]]));
 const selected=new Map(),coherent=new Map(),allTrans=new Map(),Apin=new Map(),Bpin=new Map(),add1=(m,k)=>m.set(k,(m.get(k)||0)+1);
 const pinadd=(m,t,d)=>{if(!m.has(t))m.set(t,new Map());add1(m.get(t),d)};
 let witnesses=0,allEdges=0,cohEdges=0,crossTransLabels=0;
 for(const t of typesA)for(const i of idx[0])for(const j of (g===2?idx[1]:[-1])){
   const flip=(1<<i)+(g===2?1<<j:0),u=t^flip,d=D(aMap.get(t),bMap.get(u));add1(allTrans,d);allEdges++;assert(K.has(d));
   if(g===2&&j!==idx[1][0])continue;
   add1(selected,d);
   if(g===1||bit(t,i)===bit(t,j)){
     add1(coherent,d);cohEdges++;pinadd(Apin,t,d);pinadd(Bpin,u,d);
     if(!control){
       let F=1n;for(let k=0;k<rows.length;k++)if(k!==i&&k!==j)F*=bit(t,k)?rows[k].q:rows[k].p;
       assert(d===Q*F*rows[i].p,"actual coupled norm");
       const U=g===1?[1n,0n]:rows[j].P,W=g===1?[1n,0n]:rows[j].V;
       assert(N(add(mul(U,rows[i].P),mul(W,rows[i].V)))===4n*rows[i].p,"complex identity");witnesses++;
     }
   }
 }
 const hist=m=>{const h={};for(const v of m.values()){h[v]=(h[v]||0)+1}return h};
 const pinHist=(m,ts)=>{const h={};for(const t of ts){const d=m.get(t),v=d?Math.max(...d.values()):0;h[v]=(h[v]||0)+1}return h};
 if(!control){assert(coherent.size===2**L-1,"exact coherent palette");for(let k=1;k<=L;k++){let bin=1;for(let i=1;i<=k;i++)bin=bin*(L-i+1)/i;assert(hist(coherent)[k]===bin,"fiber binomial")}}
 const jsonrows=rows.map(r=>({P:r.P.map(String),V:r.V.map(String),W:r.W.map(String),p:String(r.p),q:String(r.q)}));
 return {name,g,L,control,n,M,rows:jsonrows,tail:tail.map(z=>z.map(String)),Q:String(Q),rawRadius2:String(radius),gcd:String(G),subperiod:true,K:K.size,minA,minB,completeEdges:n*n,allTransversalEdges:allEdges,allTransversalPalette:allTrans.size,selectedEdges:M*L,selectedPalette:selected.size,coherentEdges:cohEdges,coherentPalette:coherent.size,coherentMaxFiber:Math.max(...coherent.values()),coherentHistogram:hist(coherent),maxPerPinA:pinHist(Apin,typesA),maxPerPinB:pinHist(Bpin,typesB),witnesses};
}
console.log(JSON.stringify(buildCoupledCases().map(evaluateCoupled),null,2));
