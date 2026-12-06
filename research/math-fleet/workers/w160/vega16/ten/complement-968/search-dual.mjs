// Optional discovery helper. Supply integer rows with ten entries.
// A returned list is a candidate nonnegative row combination. Recheck its inequalities
// with exact integer dot products. Null or uncertain supplies no negative certificate.
export function separ(A) {
 let best=0;for(let ri=0;ri<A.length;ri++)if(A[ri].every(x=>x<=0))return [[ri,'1']];
 let n=A.length,m=10,mag=1;for(const r of A)for(const a of r)mag=Math.max(Math.abs(a),mag);
 const K=mag+1,T=Array.from({length:11},(_,j)=>j<10?Float64Array.from([...A.map(v=>(K+v[j])/K),1]):Float64Array.from([...A.map(()=>-1),0])),basis=Array.from({length:10},(_,j)=>n+j),free=Array.from({length:n},(_,i)=>i);
 for(let iter=0;iter<500;iter++){let j=-1;for(let i=0;i<n;i++)if(T[m][i]<-2e-11&&(j<0||T[m][i]<T[m][j]-2e-11||Math.abs(T[m][i]-T[m][j])<=2e-11&&free[i]<free[j]))j=i;
 if(j<0){if(T[m][n]<1-3e-8)return null;
 const live=basis.map((x,i)=>[x,i]).filter(([x,i])=>x<n&&T[i][n]>1e-10);
 function valid(w){if(w.some(a=>a<=0n)||w.length===0)return false;for(let i=0;i<10;i++)if(live.reduce((s,[b],j)=>s+BigInt(A[b][i])*w[j],0n)>0n)return false;return live.map(([b],j)=>[b,String(w[j])])}
 for(const z of [100,10000,1e7]){let x=valid(live.map(([_,i])=>BigInt(Math.round(T[i][n]*z))));if(x)return x}
 const M=Array.from({length:10},(_,k)=>basis.map(x=>BigInt(x<n?K+A[x][k]:x===n+k?1:0)));function det(input){const u=input.map(r=>r.slice());let sign=1n,last=1n;for(let a=0;a<9;a++){if(u[a][a]===0n){let b=a+1;while(b<10&&u[b][a]===0n)b++;if(b===10)return 0n;[u[a],u[b]]=[u[b],u[a]];sign=-sign}const d=u[a][a];for(let b=a+1;b<10;b++)for(let c=a+1;c<10;c++)u[b][c]=(u[b][c]*d-u[a][c]*u[b][a])/last;last=d;}return sign*u[9][9]}
 const den=det(M);if(den){const s=den<0n?-1n:1n,w=live.map(([_,idx])=>s*det(M.map(r=>r.map((x,k)=>k===idx?1n:x))));const v=valid(w);if(v){const gcd=(u,v)=>v?gcd(v,u%v):u,d=w.reduce(gcd);return v.map(([i,z])=>[i,String(BigInt(z)/d)])}}
 return 'uncertain';
 }
 let r=-1;for(let i=0;i<m;i++)if(T[i][j]>2e-11&&(r<0||T[i][n]/T[i][j]<T[r][n]/T[r][j]-2e-11||Math.abs(T[i][n]/T[i][j]-T[r][n]/T[r][j])<=2e-11&&basis[i]<basis[r]))r=i;if(r<0)return 'uncertain';
 const v=1/T[r][j];for(let i=0;i<=m;i++)if(i!==r&&Math.abs(T[i][j])>1e-14){const a=T[i][j];for(let u=0;u<=n;u++)if(u!==j)T[i][u]-=a*T[r][u]*v;T[i][j]=-a*v}for(let u=0;u<=n;u++)if(u!==j)T[r][u]*=v;T[r][j]=v;[basis[r],free[j]]=[free[j],basis[r]]
 }return 'uncertain'
}
