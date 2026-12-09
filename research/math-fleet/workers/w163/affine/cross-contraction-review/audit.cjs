function audit(){
 let seed=0x163c205; const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}; const bit=()=>rnd()>>>31;
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 const xor=(a,b)=>a.map((v,i)=>v^b[i]);
 const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
 const dot=(a,b)=>parity(a&b);
 const rank=(arr,n)=>{const a=arr.slice();let r=0;for(let k=0;k<n;k++){let i=r;while(i<a.length&&!(a[i]&(1<<k)))i++;if(i===a.length)continue;[a[r],a[i]]=[a[i],a[r]];for(let j=r+1;j<a.length;j++)if(a[j]&(1<<k))a[j]^=a[r];r++}return r};
 const nullspace=(a,n)=>{const basis=[];for(let x=1;x<(1<<n);x++){if(a.some(y=>dot(y,x)))continue;if(rank([...basis,x],n)>basis.length)basis.push(x)}return basis};
 const matvec=(a,x)=>a.reduce((v,y,i)=>v|(dot(y,x)<<i),0);
 const bil=(a,x,y)=>dot(x,matvec(a,y));
 const restrict=(a,B)=>B.map(x=>B.reduce((v,y,i)=>v|(bil(a,x,y)<<i),0));
 const alt=(n,forbid=0)=>{let a=Array(n).fill(0);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(i<forbid&&j<forbid)&&bit()){a[i]^=1<<j;a[j]^=1<<i}return a};
 const fromMask=(n,z)=>{let a=Array(n).fill(0),k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++,k++)if(z&(1<<k)){a[i]^=1<<j;a[j]^=1<<i}return a};
 const contraction=(a,B,n)=>rank(B.map(x=>matvec(a,x)),n);
 const cts={pairChecks:0,strictContractionGains:0,orthogonalSlackChecks:0,isotropicPairs:0,strictIsotropicGains:0,schurChecks:0,scalarFibers:0,linearizedFibers:0,nontrivialLinearizedFibers:0,affineParallelograms:0,rankListCounts:0,crossPackingChecks:0};
 function pair(A,M,n){const C=xor(A,M),a=rank(A,n),c=rank(C,n),r=rank(M,n),R=nullspace(M,n),u=contraction(A,R,n),v=rank(restrict(A,R),R.length);assert(a+c>=r+2*u,"contraction");if(u>v)cts.strictContractionGains++;let K=n-rank([...A,...M],n);let slack=r-((n-a-K)+(n-c-K));assert(a+c-r-2*u===slack&&slack>=0,"slack");cts.pairChecks++;cts.orthogonalSlackChecks++}
 for(let n=1;n<=4;n++){let N=1<<(n*(n-1)/2);for(let i=0;i<N;i++)for(let j=0;j<N;j++)pair(fromMask(n,i),fromMask(n,j),n)}
 for(let trial=0;trial<600;trial++){const n=3+rnd()%7,w=rnd()%(n+1),A=alt(n),M=alt(n,w),W=Array.from({length:w},(_,i)=>1<<i),B=restrict(A,W),b=rank(B,w),t=contraction(M,W,n),W0=nullspace(B,w),t0=contraction(M,W0,n),r=rank(M,n);pair(A,M,n);assert(rank(A,n)+rank(xor(A,M),n)>=2*b+r-2*t+2*t0,"isotropic");cts.isotropicPairs++;if(t0>0)cts.strictIsotropicGains++}
 function blocks(A,b,w,n){const p=n-w,mask=(1<<p)-1,E=Array.from({length:p},(_,i)=>A[w+i]&((1<<b)-1)),C=A.slice(b,w).map(z=>(z>>w)&mask),D=A.slice(w).map(z=>(z>>w)&mask);const J=Array.from({length:b},(_,i)=>1<<(i^1));const F=D.map((z,i)=>E.reduce((v,e,j)=>v^(bil(J,E[i],e)<<j),z));const L=nullspace(C,p),t=rank(C,p),R=restrict(F,L);return {C,E,F,L,t,R,rank: b+2*t+rank(R,L.length)}}
 for(let trial=0;trial<280;trial++){let n=4+rnd()%6,w=1+rnd()%(n-1),p=n-w,b=2*(rnd()%(Math.floor(w/2)+1)),h=2+rnd()%5;let T=alt(n,w);for(let i=0;i<b;i+=2){T[i]^=1<<(i+1);T[i+1]^=1<<i}const Ms=Array.from({length:h},()=>alt(n,w));if(trial%3===0){ // guarantee some nontrivial linearized directions: E images in even coordinate J, C zero
 const A=Ms[h-1];for(let i=0;i<w;i++)if(i>=b||i%2===1){for(let j=w;j<n;j++){if(A[i]&(1<<j)){A[i]^=1<<j;A[j]^=1<<i}}}}
 const arr=[T];for(let i=0;i<h;i++){let k=1<<i;for(let j=0;j<k;j++)arr.push(xor(arr[j],Ms[i]))}
 const Z=arr.map(A=>blocks(A,b,w,n));let Cgroups=new Map(),Ggroups=new Map(),odd=0;for(let i=1;i<b;i+=2)odd|=1<<i;
 for(let a=0;a<arr.length;a++){let z=Z[a];assert(rank(arr[a],n)===z.rank,"Schur");cts.schurChecks++;let k=z.C.join(","),l=k+"|"+z.E.map(e=>e&odd).join(",");if(!Cgroups.has(k))Cgroups.set(k,[]);Cgroups.get(k).push(a);if(!Ggroups.has(l))Ggroups.set(l,[]);Ggroups.get(l).push(a)}
 for(const g of Ggroups.values()){cts.linearizedFibers++;if(g.length>1)cts.nontrivialLinearizedFibers++;const a=g[0],S=new Set(g);for(let i=0;i<g.length;i++)for(let j=i;j<g.length;j++){const d=a^g[i]^g[j];assert(S.has(d),"fiber affine");assert(xor(Z[a].R,Z[d].R).every((z,k)=>z===(Z[g[i]].R[k]^Z[g[j]].R[k])),"Schur affine");cts.affineParallelograms++}}
 for(let radius=0;radius<=n;radius++){const direct=arr.filter(A=>rank(A,n)<=radius).length;let count=0;for(const g of Cgroups.values()){const t=Z[g[0]].t;if(b+2*t<=radius)for(const a of g)if(rank(Z[a].R,Z[a].L.length)<=radius-b-2*t)count++}assert(direct===count,"list count");cts.rankListCounts++}
 for(const g of Cgroups.values()){cts.scalarFibers++;assert(g.every(a=>Z[a].t===Z[g[0]].t),"fixed cross rank")}
 const cross=Array.from(Cgroups.values(),g=>Z[g[0]].C);for(let s=0;s<=Math.min(w-b,p);s++){let low=cross.filter(C=>rank(C,p)<=s);for(let i=0;i<low.length;i++)for(let j=i+1;j<low.length;j++){assert(rank(xor(low[i],low[j]),p)<=2*s,"packing");cts.crossPackingChecks++}}
 }
 // Explicit F4 multiplication matrices (x^2+x+1); b=4,d=2,r=5.
 const field=[ [0,0],[1,2],[2,3],[3,1] ];let n=8,w=6,b=4,r=5,T=Array(n).fill(0);for(let i=0;i<b;i+=2){T[i]=1<<(i+1);T[i+1]=1<<i}let low=0;for(let C of field){let A=T.slice();for(let i=0;i<2;i++)for(let j=0;j<2;j++)if(C[i]&(1<<j)){A[b+i]^=1<<(w+j);A[w+j]^=1<<(b+i)}if(rank(A,n)<=r)low++;assert(rank(xor(A,T),n)<=r,"raw radius")}assert(low===1,"strict example");return cts;
}
console.log(JSON.stringify(audit(),null,2));
