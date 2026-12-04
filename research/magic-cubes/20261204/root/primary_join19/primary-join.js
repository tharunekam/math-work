function primaryJoin(files){
 const mod=(x,p)=>(x%p+p)%p, mb=(x,m)=>(x%m+m)%m,key=P=>P?P.join(","):"O",dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),assert=(v,s)=>{if(!v)throw Error(s)},R=n=>Array.from({length:n},(_,i)=>i),gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 const ps=[71,251,107];
 const gs=[7,9,10].map(r=>{let b=JSON.parse(files[`base${r}.json`].text),l=JSON.parse(files[`local${r}.json`].text),U=files[`gram${r}.log`].text.split("\n")[0].slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))),mv=v=>U.map(a=>dot(a,v.map(BigInt)));return {r,D:BigInt(files[`base${r}.json`].text.match(/"D"\s*:\s*(\d+)/)[1]),G:b.ordinary,T:l.kernel.map(mv),S:(r===7?l.representatives:[l.coset]).map(mv)}});
 function field(p,g){let d=Number(g.D%BigInt(p)),iv=Array(p).fill(0);assert(d,"bad prime");iv[1]=1;for(let a=2;a<p;a++)iv[a]=mod(-Math.floor(p/a)*iv[p%a],p);
 const add=(P,Q)=>{if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(x===u&&mod(y+v,p)===0)return null;let m=mod((x===u?3*x*x:v-y)*iv[mod(x===u?2*y:u-x,p)],p),a=mod(m*m-x-u,p);return [a,mod(m*(x-a)-y,p)]};
 const mul=(P,n)=>{if(n<0n)return mul(P&&[P[0],mod(-P[1],p)],-n);let Q=null;while(n){if(n&1n)Q=add(Q,P);P=add(P,P);n>>=1n}return Q};
 const G=g.G.map(P=>{let q=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!q[0][1]){assert(!q[1][1],"pole");return null}assert(q[1][1],"pole");return q.map(([a,b])=>mod(a*iv[b],p))});
 for(let P of G)if(P)assert(mod(P[1]**2-P[0]**3+432*d*d,p)===0,"curve");
 const lin=v=>v.reduce((P,n,i)=>add(P,mul(G[i],n)),null),ratio=P=>{if(!P)return p-1;let a=mod(36*d+P[1],p),b=mod(36*d-P[1],p);assert(a||b,"ratio");return b?mod(a*iv[b],p):p};
 function image(H){let L=[null],S=new Set(["O"]);for(let t=0;t<L.length;t++)for(let Q of H){let A=add(L[t],Q),s=key(A);if(!S.has(s)){S.add(s);L.push(A)}}return L}
 const H=g.T.map(lin),I=image(H),N=I.length;
 let cyclic=null;for(let P of I){let L=[null],Q=P;while(Q){L.push(Q);Q=add(Q,P)}if(L.length===N){cyclic=L;break}}
 assert(cyclic,"native image not cyclic");
 const labels=new Map(cyclic.map((P,i)=>[key(P),i]));return {p,N,cyclic,H,labels,lin,ratio,add,iv};
 }
 const Fs=gs.map(g=>ps.map(p=>field(p,g)));
 const orders=Fs.map(row=>row.map(f=>f.N)),ms=orders.map(row=>row.map((n,i)=>gcd(n,row.filter((_,j)=>i!==j).reduce(lcm,1))));
 // Goursat kernel: multiplying an element supported by an arbitrary lift at
 // i by lcm(other N) kills other coordinates and generates m_i G_i.
 // Thus the joint subgroup is the full preimage of this finite label image.
 function latticeIndex(gens,m){let A=[...gens,...m.map((v,i)=>m.map((_,j)=>i===j?v:0))].map(v=>v.map(BigInt));for(let k=0;k<m.length;k++){let i=A.findIndex((v,j)=>j>=k&&v[k]);assert(i>=k,"rank");[A[k],A[i]]=[A[i],A[k]];for(let j=k+1;j<A.length;j++)while(A[j][k]){let q=A[k][k]/A[j][k];A[k]=A[k].map((x,l)=>x-q*A[j][l]);[A[k],A[j]]=[A[j],A[k]]}if(A[k][k]<0n)A[k]=A[k].map(x=>-x)}assert(A.slice(m.length).every(v=>v.every(x=>!x)),"residual");return A.slice(0,m.length).reduce((s,v,i)=>s*v[i],1n)}
 const Js=Fs.map((row,a)=>{let m=ms[a],gen=R(gs[a].r).map(j=>row.map((f,i)=>f.labels.get(key(f.H[j]))%m[i])),enc=v=>(v[0]*m[1]+v[1])*m[2]+v[2],seen=new Set([0]),L=[[0,0,0]],masks=Array(m[0]*m[1]).fill(0n);for(let t=0;t<L.length;t++)for(let g of gen){let q=L[t].map((v,i)=>(v+g[i])%m[i]),s=enc(q);if(!seen.has(s)){seen.add(s);L.push(q)}}
 const idx=latticeIndex(gen,m);assert(BigInt(L.length)*idx===BigInt(m.reduce((a,b)=>a*b,1)),"independent lattice index");
 for(let [x,y,z] of L)masks[x*m[1]+y]|=1n<<BigInt(z);
 const full=BigInt(L.length)*orders[a].reduce((s,v,i)=>s*BigInt(v/m[i]),1n);return {gen,masks,size:L.length,full,idx,labels:L};
 });
 const ok=(a,b,c,p)=>{let q=[a,b,c].map(x=>x===p?[1,0]:[x,1]);return mod(q[0][0]*q[1][0]*q[2][0]-q[0][1]*q[1][1]*q[2][1],p)===0};
 function weights(pi,j){
 let p=ps[pi],M=ms.map(x=>x[pi]),O=Fs.map((row,a)=>{let f=row[pi],s=f.lin(gs[a].S[a===0?j:0]);return f.cyclic.map((Q,i)=>[f.ratio(f.add(s,Q)),i%M[a]])});
 let third=new Map();for(let c of O[2]){if(!third.has(c[0]))third.set(c[0],[]);third.get(c[0]).push(c[1])}
 const W=new Map();let count=0,nonboundary=0;
 const inc=(x,y,z)=>{let k=(x*M[1]+y)*M[2]+z;W.set(k,(W.get(k)||0)+1);count++};
 for(let [a,x] of O[0])for(let [b,y] of O[1]){
 if((a===0&&b===p)||(a===p&&b===0)){for(let [,z] of O[2])inc(x,y,z);continue}
 let req=a===0||b===0?p:a===p||b===p?0:Fs[0][pi].iv[a*b%p];for(let z of third.get(req)||[]){inc(x,y,z);if(a>0&&a<p&&b>0&&b<p)nonboundary++}
 }
 // independent raw triple loop checks exact count and every character weight
 let V=new Map(),total2=0;for(let [a,x] of O[0])for(let [b,y] of O[1])for(let [c,z] of O[2])if(ok(a,b,c,p)){let k=(x*M[1]+y)*M[2]+z;V.set(k,(V.get(k)||0)+1);total2++}
 assert(total2===count&&V.size===W.size&&[...W].every(([k,v])=>V.get(k)===v),"direct homogeneous audit");
 return {count,nonboundary,W:[...W].map(([k,v])=>[Math.floor(k/(M[1]*M[2])),Math.floor(k/M[2])%M[1],k%M[2],v])};
 }
 const results=[];for(let j=0;j<gs[0].S.length;j++){
 const ws=ps.map((_,pi)=>weights(pi,j)),cache=new Map();let weighted=0n,pairWeights=0,compatiblePairs=0;
 for(let [x,y,z,w] of ws[0].W)for(let [a,b,c,v] of ws[1].W){
 let masks=[Js[0].masks[x*ms[0][1]+a],Js[1].masks[y*ms[1][1]+b],Js[2].masks[z*ms[2][1]+c]];
 if(masks.some(x=>!x))continue;compatiblePairs++;pairWeights+=w*v;
 let k=masks.join(","),t=cache.get(k);if(t===undefined){t=0;for(let [d,e,f,n] of ws[2].W)if((masks[0]>>BigInt(d)&1n)&&(masks[1]>>BigInt(e)&1n)&&(masks[2]>>BigInt(f)&1n))t+=n;cache.set(k,t)}
 weighted+=BigInt(w*v*t);
 }

 const hist=ws.map(w=>{let A=Array.from({length:3},()=>Array(3).fill(0));for(let [,y,z,n] of w.W)A[y%3][z%3]+=n;return A});
 assert(Js[0].size===1728 && Js[1].size===15552 && Js[2].size===15552,"character indices");
 assert(Js[1].gen.every(([x,y,z])=>mod(x-y+z,3)===0),"rank9 relation");
 assert(Js[2].gen.every(([x,y,z])=>mod(x-y,3)===0),"rank10 relation");
 let compressed=0n;
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)compressed+=BigInt(hist[0][a][b])*BigInt(hist[1][c][b])*BigInt(hist[2][mod(c-a,3)][d]);
 assert(compressed===weighted,"independent mod3 convolution");
 const den=Js.reduce((s,J)=>s*J.full,1n),pairden=orders.reduce((s,row,a)=>{let m=gcd(row[0],row[1]),n=new Set(Js[a].labels.map(([x,y])=>(x%m)*m+y%m)).size;return s*BigInt(n*(row[0]/m)*(row[1]/m))},1n);
 const independent=ws.reduce((s,W)=>s*BigInt(W.count),1n),independentDen=orders.flat().reduce((s,n)=>s*BigInt(n),1n);
 results.push({coset:j,histograms:hist,mod3_convolution:compressed.toString(),per_prime:ws.map(w=>({passing:w.count,regular:w.nonboundary,weighted_labels:w.W.length})),pair_compatible_weight:pairWeights,pair_possible:pairden.toString(),joint_passing:weighted.toString(),joint_possible:den.toString(),independent_passing:independent.toString(),independent_possible:independentDen.toString(),compatible_label_pairs:compatiblePairs,third_mask_patterns:cache.size});
 }
 return {scope:"Exact full native image count for the three-prime system 71,251,107. All coefficient heights; no claim about other primes or the rational equation. Full subgroup reconstructed from shared characters via lcm-killing argument.",primes:ps,inputs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.blob])),orders,shared_moduli:ms,axes:Js.map(J=>({generator_labels:J.gen,character_image_size:J.size,independent_lattice_index:J.idx.toString(),full_joint_image_size:J.full.toString()})),results};
}
