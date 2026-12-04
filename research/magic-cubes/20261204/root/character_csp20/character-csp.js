function characterCSP(files){
 const mod=(x,p)=>(x%p+p)%p, mb=(x,m)=>(x%m+m)%m,key=P=>P?P.join(","):"O",dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),assert=(v,s)=>{if(!v)throw Error(s)},R=n=>Array.from({length:n},(_,i)=>i),gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 const ps=[71,251,107,193,79,11];
 const gs=[7,9,10].map(r=>{let b=JSON.parse(files[`base${r}.json`].text),l=JSON.parse(files[`local${r}.json`].text),U=files[`gram${r}.log`].text.split("\n")[0].slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))),mv=v=>U.map(a=>dot(a,v.map(BigInt)));return {r,D:BigInt(files[`base${r}.json`].text.match(/"D"\s*:\s*(\d+)/)[1]),G:b.ordinary,T:l.kernel.map(mv),S:(r===7?l.representatives:[l.coset]).map(mv)}});
 function field(p,g){let d=Number(g.D%BigInt(p)),iv=Array(p).fill(0);assert(d,"bad prime");iv[1]=1;for(let a=2;a<p;a++)iv[a]=mod(-Math.floor(p/a)*iv[p%a],p);
 const add=(P,Q)=>{if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(x===u&&mod(y+v,p)===0)return null;let m=mod((x===u?3*x*x:v-y)*iv[mod(x===u?2*y:u-x,p)],p),a=mod(m*m-x-u,p);return [a,mod(m*(x-a)-y,p)]};
 const mul=(P,n)=>{if(n<0n)return mul(P&&[P[0],mod(-P[1],p)],-n);let Q=null;while(n){if(n&1n)Q=add(Q,P);P=add(P,P);n>>=1n}return Q};
 const G=g.G.map(P=>{let q=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!q[0][1]){assert(!q[1][1],"pole");return null}assert(q[1][1],"pole");return q.map(([a,b])=>mod(a*iv[b],p))});
 for(let P of G)if(P)assert(mod(P[1]**2-P[0]**3+432*d*d,p)===0,"curve");
 const lin=v=>v.reduce((P,n,i)=>add(P,mul(G[i],n)),null),ratio=P=>{if(!P)return p-1;let a=mod(36*d+P[1],p),b=mod(36*d-P[1],p);assert(a||b,"ratio");return b?mod(a*iv[b],p):p};
 function image(H){let L=[null],S=new Set(["O"]);for(let t=0;t<L.length;t++)for(let Q of H){let A=add(L[t],Q),s=key(A);if(!S.has(s)){S.add(s);L.push(A)}}return L}
 const H=g.T.map(lin),I=image(H),N=I.length;

 const span=P=>{let L=[null],Q=P;while(Q){L.push(Q);Q=add(Q,P)}return L};
 const L=I.map(span).sort((a,b)=>b.length-a.length)[0],n=L.length,m=N/n;let M=null;
 for(let Q of I){let A=span(Q);if(A.length!==m)continue;let S=new Set(L.flatMap(P=>A.map(Q=>key(add(P,Q)))));if(S.size===N){M=A;break}}
 assert(M,"decomposition");const labels=new Map(),points=[];for(let i=0;i<n;i++)for(let j=0;j<m;j++){let P=add(L[i],M[j]);labels.set(key(P),m===1?[i]:[i,j]);points.push(P)}
 assert(labels.size===N,"coordinates");
 for(let P of points)for(let Q of H){let a=labels.get(key(P)),b=labels.get(key(Q)),c=labels.get(key(add(P,Q)));assert(c&&c.every((x,i)=>x===(a[i]+b[i])%(i===0?n:m)),"group coordinates")}
 return {p,N,orders:m===1?[n]:[n,m],points,H,labels,lin,ratio,add,iv};
 }
 const Fs=gs.map(g=>ps.map(p=>field(p,g)));
 const zero=n=>Array(n).fill(0n), av=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]), prod=a=>a.reduce((s,v)=>s*BigInt(v),1n), js=x=>JSON.parse(JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v));
 function triangular(rows,d,tracks){
   let A=rows.map(v=>v.map(BigInt)),T=tracks?.map(v=>v.slice());
   function swap(i,j){[A[i],A[j]]=[A[j],A[i]];if(T)[T[i],T[j]]=[T[j],T[i]]}
   function sub(i,j,q){A[i]=av(A[i],A[j],-q);if(T)T[i]=av(T[i],T[j],-q)}
   function negate(i){A[i]=A[i].map(x=>-x);if(T)T[i]=T[i].map(x=>-x)}
   for(let k=0;k<d;k++){let i=A.findIndex((v,j)=>j>=k&&v[k]);assert(i>=k,"rank");swap(k,i);for(let j=k+1;j<A.length;j++)while(A[j][k]){sub(k,j,A[k][k]/A[j][k]);swap(k,j)}if(A[k][k]<0n)negate(k)}
   assert(A.slice(d).every(v=>v.every(x=>!x)),"residual");
   for(let k=0;k<d;k++)for(let j=0;j<k;j++)sub(j,k,(A[j][k]-mb(A[j][k],A[k][k]))/A[k][k]);
   return {B:A.slice(0,d),T:T?.slice(0,d),K:T?.slice(d)};
 }
 function reduce(v,B){v=v.map(BigInt);for(let k=0;k<B.length;k++)v=av(v,B[k],-(v[k]-mb(v[k],B[k][k]))/B[k][k]);return v}
 function axis(row,a){
   let m=row.flatMap(f=>f.orders),d=m.length,r=gs[a].r,g=R(r).map(j=>row.flatMap(f=>f.labels.get(key(f.H[j])))),Dg=m.map((v,i)=>m.map((_,j)=>i===j?v:0));
   let {B,T,K}=triangular([...g,...Dg],d,[...R(r).map(i=>R(r).map(j=>BigInt(i===j))),...Dg.map(()=>zero(r))]);
   let diag=B.map((v,i)=>Number(v[i])),D=Number(prod(diag)),image=prod(m)/BigInt(D);
   let encode=v=>v.reduce((s,x,i)=>s*diag[i]+Number(x),0),dec=i=>{let a=Array(d);for(let k=d-1;k>=0;k--){a[k]=BigInt(i%diag[k]);i=Math.floor(i/diag[k])}return a};
   let lab=v=>encode(reduce(v,B)),local=[],offset=0;
   for(let f of row){local.push(f.points.map(P=>{let v=zero(d);f.labels.get(key(P)).forEach((x,i)=>v[offset+i]=BigInt(x));return lab(v)}));offset+=f.orders.length}
   let reps=R(D).map(dec),add=R(D).map(i=>R(D).map(j=>lab(av(reps[i],reps[j])))),neg=R(D).map(i=>add[i].indexOf(0));
   assert(neg.every(x=>x>=0),"inverse");
   // Independent exhaustive dual character enumeration.
   let chars=[],cur=Array(d).fill(0);
   function walk(i){if(i===d){if(g.every(v=>v.reduce((s,x,j)=>s+x*cur[j],0)%D===0))chars.push(cur.slice());return}
      let step=D/gcd(D,m[i]);for(let x=0;x<D;x+=step){cur[i]=x;walk(i+1)}}
   walk(0);assert(chars.length===D,"dual character count");
   const sig=v=>chars.map(c=>mod(v.reduce((s,x,j)=>s+Number(x)*c[j],0),D)).join(",");
   assert(new Set(reps.map(sig)).size===D,"dual separates quotient");
   for(let i=0;i<D;i++)for(let j=0;j<D;j++)assert(sig(av(reps[i],reps[j]))===sig(reps[add[i][j]]),"dual addition");
   let kb=triangular(K,r).B,detK=kb.reduce((s,v,i)=>s*v[i],1n);assert(detK===image,"kernel determinant");
   const nativeLabels=n=>m.map((M,i)=>Number(mb(n.reduce((s,x,j)=>s+x*BigInt(g[j][i]),0n),BigInt(M))));
   assert(kb.every(v=>nativeLabels(v).every(x=>x===0)),"kernel rows");
   offset=0;for(let pi=0;pi<row.length;pi++){let f=row[pi];for(let j=0;j<f.N;j++){let v=zero(d);f.labels.get(key(f.points[j])).forEach((x,i)=>v[offset+i]=BigInt(x));assert(sig(v)===sig(reps[local[pi][j]]),"dual projection")}offset+=f.orders.length}
   const lift=(targets,coset)=>{
     let v=targets.flatMap((j,pi)=>row[pi].labels.get(key(row[pi].points[j]))).map(BigInt),old=v.slice(),n=zero(r);
     for(let k=0;k<d;k++){assert(v[k]%B[k][k]===0n,"nonmember");let q=v[k]/B[k][k];v=av(v,B[k],-q);n=av(n,T[k],q)}
     assert(v.every(x=>!x),"lift remainder");
     for(let k=0;k<r;k++){let h=kb[k][k],q=(n[k]-mb(n[k]+h/2n,h)+h/2n)/h;n=av(n,kb[k],-q)}
     assert(nativeLabels(n).every((x,i)=>BigInt(x)===old[i]),"native coefficient lift");
     let s=gs[a].S[a===0?coset:0],ordinary=n.reduce((v,x,i)=>av(v,gs[a].T[i],x),s.slice());
     assert(row.every((f,i)=>key(f.lin(ordinary))===key(f.add(f.lin(s),f.points[targets[i]]))),"elliptic point lift");
     return {native:n,ordinary}
   };
   return {m,g,B,diag,D,image,local,add,neg,chars,kb,lift};
 }
 const ok=(a,b,c,p)=>{let q=[a,b,c].map(x=>x===p?[1,0]:[x,1]);return mod(q[0][0]*q[1][0]*q[2][0]-q[0][1]*q[1][1]*q[2][1],p)===0};
 function joined(k,samples){
   const ax=Fs.map((row,a)=>axis(row.slice(0,k),a)),[A,B,C]=ax.map(x=>x.D),size=A*B*C,enc=(a,b,c)=>(a*B+b)*C+c,dec=i=>[Math.floor(i/(B*C)),Math.floor(i/C)%B,i%C];
   const neg=R(size).map(i=>enc(...dec(i).map((v,a)=>ax[a].neg[v])));
   let trans=new Map();function translation(y){if(!trans.has(y)){let b=dec(y);let t=new Uint32Array(size);for(let i=0;i<size;i++)t[i]=enc(...dec(i).map((v,a)=>ax[a].add[v][b[a]]));trans.set(y,t)}return trans.get(y)}
   function conv(X,Y){let out=new Map();for(let [y,list] of Y){let w=BigInt(list.length),t=translation(y);for(let [x,v] of X){let j=t[x];out.set(j,(out.get(j)||0n)+v*w)}}return out}
   const results=[],den=prod(ax.map(x=>x.image));let seed=20261204;
   const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
   function rand(n){assert(n>0n,"random bound");let bits=n.toString(2).length,x;do{x=0n;for(let b=0;b<bits;b+=32)x=(x<<32n)+BigInt(random());x&=(1n<<BigInt(bits))-1n}while(x>=n);return x}
   const fresh=[17,29,397,311,317,359,307,313,347,353,61,67,97,103,127,163,211,229,241,331].filter(p=>!ps.slice(0,k).includes(p)&&gs.every(g=>g.D%BigInt(p)!==0n)),FF=samples?fresh.map(p=>gs.map(g=>field(p,g))):[];
   for(let j=0;j<gs[0].S.length;j++){
     const weights=[];
     for(let pi=0;pi<k;pi++){
       let p=ps[pi],O=Fs.map((row,a)=>{let f=row[pi],s=f.lin(gs[a].S[a===0?j:0]);return f.points.map((Q,i)=>({r:f.ratio(f.add(s,Q)),l:ax[a].local[pi][i],i}))}),W=new Map(),third=new Map();
       for(let c of O[2]){if(!third.has(c.r))third.set(c.r,[]);third.get(c.r).push(c)}
       const inc=(a,b,c)=>{let l=enc(a.l,b.l,c.l);if(!W.has(l))W.set(l,[]);W.get(l).push([a.i,b.i,c.i])};
       for(let a of O[0])for(let b of O[1]){if((a.r===0&&b.r===p)||(a.r===p&&b.r===0)){for(let c of O[2])inc(a,b,c);continue}let req=a.r===0||b.r===0?p:a.r===p||b.r===p?0:Fs[0][pi].iv[a.r*b.r%p];for(let c of third.get(req)||[])inc(a,b,c)}
       let V=new Map();for(let a of O[0])for(let b of O[1])for(let c of O[2])if(ok(a.r,b.r,c.r,p)){let l=enc(a.l,b.l,c.l);V.set(l,(V.get(l)||0)+1)}
       assert(V.size===W.size&&[...W].every(([l,t])=>V.get(l)===t.length),"direct ratio histogram");
       weights.push(W)
     }
     let prefix=[new Map([[0,1n]])];for(let W of weights)prefix.push(conv(prefix.at(-1),W));
     let suffix=Array(k+1);suffix[k]=new Map([[0,1n]]);for(let i=k-1;i>=0;i--)suffix[i]=conv(suffix[i+1],weights[i]);
     let total=prefix[k].get(0)||0n;assert(total===(suffix[0].get(0)||0n),"reverse convolution");
     assert([...prefix[k]].every(([l,v])=>suffix[0].get(l)===v)&&prefix[k].size===suffix[0].size,"full reverse distribution");
     let record={coset:j,per_prime:weights.map(W=>({labels:W.size,point_triples:[...W.values()].reduce((s,v)=>s+v.length,0)})),prefix_states:prefix.map(x=>x.size),joint_passing:total,joint_possible:den};
     if(samples&&total){let best=[],hist=Array(fresh.length+1).fill(0),seen=new Set(),distinct=0;
       for(let t=0;t<samples;t++){
         let q=0,choices=[];for(let i=0;i<k;i++){let opts=[],sum=0n;for(let [l,L] of weights[i]){let next=translation(l)[q],w=(suffix[i+1].get(neg[next])||0n)*BigInt(L.length);if(w){opts.push({l,L,next,w});sum+=w}}assert(sum===(suffix[i].get(neg[q])||0n),"conditional mass");let z=rand(sum),chosen;for(let o of opts){if(z<o.w){chosen=o;break}z-=o.w}assert(chosen,"draw");q=chosen.next;choices.push(chosen.L[Number(rand(BigInt(chosen.L.length)))])}assert(q===0,"selected joint member");
         let s=choices.flat().join(",");if(!seen.has(s)){seen.add(s);distinct++}
         let lifts=ax.map((x,a)=>x.lift(choices.map(c=>c[a]),j)),vs=lifts.map(x=>x.ordinary);
         let pass=fresh.filter((p,i)=>ok(...FF[i].map((f,a)=>f.ratio(f.lin(vs[a]))),p));hist[pass.length]++;
         let score=lifts.flatMap(x=>x.native).reduce((s,x)=>s+x*x,0n);
         let candidate={choices,lifts,pass,score};best.push(candidate);best.sort((a,b)=>b.pass.length-a.pass.length||(a.score<b.score?-1:a.score>b.score?1:0));if(best.length>4)best.pop()
       }
       record.sampling={samples,distinct,fresh_primes:fresh,pass_count_histogram:hist,best};
     }
     results.push(record)
   }
   return {primes:ps.slice(0,k),quotient_size:size,axes:ax.map(x=>({orders:x.m,generators:x.g,hermite:x.B,quotient_order:x.D,full_joint_image:x.image,dual_characters:x.chars,native_kernel:x.kb})),joint_possible:den,results}
 }
 return js({scope:"Exact multi-prime joint finite-group reduction counts for the fixed rank-7/9/10 surface. All coefficient heights for these necessary conditions only. Includes noncyclic images. Sampling is nonexhaustive.",input_blobs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.blob])),five:joined(5,0),six:joined(6,64)});
}
