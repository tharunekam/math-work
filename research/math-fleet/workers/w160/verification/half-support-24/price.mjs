// Pricing and exact mass recovery from W160 source a15e020ca7a67978f345cf982336652a99e0b50b.
import fs from 'node:fs';
function policySearch(points,edges,budget,seed) {
function exactMasses(idx,columns,threshold){
 const n=idx.length, sum=idx.reduce((s,z)=>s+z[0],0),eps=1e-3, x=Array(n).fill(0n), pivots=[];
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){let t=a%b;a=b;b=t;}return a;};
 function clean(r){const g=r.reduce(gcd,0n);return g>1n?r.map(x=>x/g):r;}
 for(let k=0;k<55;k++){const a=idx.map(([w,i])=>columns[i][k]-threshold),v=idx.reduce((s,e,j)=>s+e[0]*a[j],0)/sum;if(Math.abs(v)>eps)continue;let b=clean(a.map(BigInt));
 for(const [p,r]of pivots){if(b[p]===0n)continue;const X=b[p],Y=r[p];b=clean(b.map((t,j)=>t*Y-X*r[j]));}
 let pi=b.findIndex(v=>v!==0n);if(pi>=0){pivots.push([pi,b]);if(pivots.length===n)return null;}}
 const used=new Set(pivots.map(r=>r[0]));for(let i=0;i<n;i++)if(!used.has(i))x[i]=BigInt(Math.max(1,Math.round(idx[i][0]*1e12)));
 for(let j=pivots.length-1;j>=0;j--){const [p,r]=pivots[j],t=r.reduce((s,v,i)=>i===p?s:s+v*x[i],0n),d=r[p],g=gcd(d,t),k=(d<0n?-d:d)/g;for(let i=0;i<n;i++)x[i]*=k;x[p]=-t*(d<0n?-1n:1n)/g;const h=x.reduce(gcd,0n);if(h>1n)for(let i=0;i<n;i++)x[i]/=h;}
 if(x.some(v=>v<=0n))return null;const M=x.reduce((s,v)=>s+v,0n);
 for(let k=0;k<55;k++)if(x.reduce((s,v,i)=>s+v*BigInt(columns[idx[i][1]][k]),0n)>M*BigInt(threshold))return null;
 return x;
}
 const S=15360,B=S*S/25,N=10, E=Array.from({length:N},()=>[]);for(let [a,b]of edges){E[a].push(b);E[b].push(a);}
 function pool(v){const pos=v.reduce((s,x,i)=>x?s|(1<<i):s,0),seen=new Set(),rows=[];let best=Infinity;for(let mask=pos;;mask=(mask-1)&pos){let t=v.map((w,i)=>mask>>i&1?w:0),need=S/2-t.reduce((s,x)=>s+x,0);if(need>=0)for(let i=0;i<10;i++){if(mask>>i&1||v[i]<need)continue;let h=t.slice();h[i]=need;const k=h.join(",");if(seen.has(k))continue;seen.add(k);let g=E.map(adj=>adj.reduce((s,j)=>s+h[j],0)),cost=g.reduce((s,k,i)=>s+k*h[i],0);if(cost<=B*1.5){best=Math.min(best,cost);rows.push({h,g,cost,code:mask+1024*i});}}if(mask===0)break;}return rows.filter(q=>best!==B||q.cost===B);}
 const P=points.map(pool),ds=P.map(p=>p.length),cross=Array.from({length:N},()=>Array(N)),pairs=[];for(let i=0;i<N;i++)for(let j=0;j<=i;j++){pairs.push([i,j]);if(i===j)continue;let a=new Int32Array(ds[i]*ds[j]),b=new Int32Array(a.length);for(let u=0;u<ds[i];u++)for(let v=0;v<ds[j];v++){let sum=0;for(let k=0;k<N;k++)sum+=P[i][u].g[k]*P[j][v].h[k];a[u*ds[j]+v]=b[v*ds[i]+u]=sum;}cross[i][j]=a;cross[j][i]=b;}
 const rand=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296),col=[],states=[],seen=new Set();let weights=Array(55).fill(1/55),warm,edge=[0,1],best=0;
 function solve(){const rows=pairs.map((p,i)=>i).filter(k=>col.some(c=>c[k]>B));const m=rows.length,n=col.length;const T=rows.map(k=>Float64Array.from([...col.map(c=>c[k]/B),1]));T.push(Float64Array.from([...Array(n).fill(-1),0]));const basic=rows.map((_,i)=>n+i),free=col.map((_,i)=>i);
 for(let step=0;step<3000;step++){let c=-1;for(let j=0;j<n;j++)if(T[m][j]<-1e-9&&(c<0||T[m][j]<T[m][c]-1e-9||Math.abs(T[m][j]-T[m][c])<=1e-9&&free[j]<free[c]))c=j;
 if(c<0){let primal=Array(n).fill(0),prices=Array(55).fill(0);for(let i=0;i<m;i++)if(basic[i]<n)primal[basic[i]]=T[i][n];for(let j=0;j<n;j++)if(free[j]>=n)prices[rows[free[j]-n]]=Math.max(0,T[m][j]);return {primal,prices,obj:T[m][n]};}
 let r=-1;for(let i=0;i<m;i++)if(T[i][c]>1e-9&&(r<0||T[i][n]/T[i][c]<T[r][n]/T[r][c]-1e-9||Math.abs(T[i][n]/T[i][c]-T[r][n]/T[r][c])<1e-9&&basic[i]<basic[r]))r=i;if(r<0){let q=Array(n).fill(0);q[free[c]]=1;return{primal:q,prices:Array(55).fill(0),obj:2};}
 const inv=1/T[r][c];for(let i=0;i<=m;i++)if(i!==r&&Math.abs(T[i][c])>1e-15){let s=T[i][c]*inv;for(let j=0;j<=n;j++)if(j!==c)T[i][j]-=T[r][j]*s;T[i][c]=-s;}
 for(let j=0;j<=n;j++)if(j!==c)T[r][j]*=inv;T[r][c]=inv;[free[c],basic[r]]=[basic[r],free[c]];}
 return null;}
 for(let t=0;t<budget;t++){const w=Array.from({length:N},()=>Array(N));for(let j=0;j<pairs.length;j++){const [a,b]=pairs[j];w[a][b]=w[b][a]=weights[j]+(t%6===0?.025*rand():0);}
 for(let run=0;run<6;run++){let q=ds.map((d,i)=>warm&&(run===0||run%3===1&&rand()<.62)?warm[i]:Math.floor(rand()*d)),order=ds.map((_,i)=>i);for(let pass=0;pass<14;pass++){for(let i=9;i>0;i--){let j=Math.floor(rand()*(i+1));[order[i],order[j]]=[order[j],order[i]];}let changed=false;for(const i of order){let min=Infinity,ans=q[i],old=0;const js=order.filter(j=>j!==i&&w[i][j]>1e-11);for(let x=0;x<ds[i];x++){let cost=w[i][i]*P[i][x].cost;for(const j of js)cost+=w[i][j]*cross[i][j][x*ds[j]+q[j]];if(x===q[i])old=cost;if(cost<min-1e-7){min=cost;ans=x;}}
 if(old>min+1e-7){q[i]=ans;changed=true;}}if(!changed)break;}
 if(run===0)warm=q.slice();const cs=pairs.map(([i,j])=>i===j?P[i][q[i]].cost:cross[i][j][q[i]*ds[j]+q[j]]),key=cs.join(",");if(!seen.has(key)){seen.add(key);col.push(cs);states.push(q);}}
 let lp=solve();if(!lp)break;best=Math.max(best,lp.obj);if(lp.obj>=1-1e-8){let idx=lp.primal.map((w,i)=>[w,i]).filter(([w])=>w>1e-8);for(let factor of [1e5,1e8,1e11]){let ints=idx.map(([w])=>BigInt(Math.round(w*factor))),mass=ints.reduce((a,b)=>a+b,0n);
 if(mass>0n&&pairs.every((_,k)=>idx.reduce((s,v,i)=>s+ints[i]*BigInt(col[v[1]][k]),0n)<=mass*BigInt(B)))return{policies:idx.flatMap((p,i)=>ints[i]===0n?[]:[[ints[i].toString(),states[p[1]].map((u,j)=>P[j][u].code)]])};}
 const q=exactMasses(idx,col,B);if(q)return {policies:idx.map((p,i)=>[q[i].toString(),states[p[1]].map((u,j)=>P[j][u].code)])};}
 let tot=lp.prices.reduce((a,b)=>a+b,0);weights=tot?lp.prices.map(x=>x/tot):Array(55).fill(1/55);edge=pairs.map((p,i)=>[p,weights[i]]).filter(([v])=>v[0]!==v[1]).sort((a,b)=>b[1]-a[1])[0][0].slice().sort((a,b)=>a-b);}
 return {edge,best};}


const {points,edges,iterations,seed}=JSON.parse(fs.readFileSync(0,'utf8'));
console.log(JSON.stringify(policySearch(points,edges,iterations,seed)));
