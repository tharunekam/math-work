'use strict';
function valuationSieve(N){let sieve=new Uint8Array(N+1),ps=[];for(let i=2;i<=N;i++)if(!sieve[i]){ps.push(i);for(let j=i*i;j<=N;j+=i)sieve[j]=1;}const count=ps.length,index=new Map(ps.map((p,i)=>[p,i]));
 // All valuations are kept without saturation; the listed knots contain all nondominated generator costs.
 let vs=ps.map(p=>{let v=new Uint8Array(N+1);for(let i=p;i<=N;i+=p)v[i]=1+v[i/p];return v;});
 let ord=[],b=[],ordFac=[];for(let i=0;i<count;i++){let p=ps[i];if(i===0){ord.push(0);b.push(0);ordFac.push([]);continue;}let t=2%p,r=1;while(t!==1){r++;t=t*2%p;}ord.push(r);let z=2n**BigInt(r)-1n,h=0,pp=BigInt(p);while(z%pp===0n){z/=pp;h++;}b.push(h);let fs=[];for(let j=0;j<count&&ps[j]<=r;j++)if(vs[j][r])fs.push([j,vs[j][r]]);ordFac.push(fs);}
 let O=Array.from({length:N+1},()=>new Uint32Array(count)),E=Array.from({length:N+1},()=>new Uint32Array(count)),items=Array.from({length:count},()=>[]),G=new Uint32Array(count),pairs=[],accepted=[];
 for(let w=2;w<=N;w++){G.fill(0);O[w].set(O[w-1]);let hs=[];for(let h=1;h*h<=w;h++)if(w%h===0){if(h<w)hs.push(h);let j=w/h;if(j<w&&j!==h)hs.push(j);}
 for(let h of hs){let j=w/h,oh=O[h];for(let a=0;a<count;a++){let z=vs[a][j]+oh[a];if(z>1000000)throw Error("period valuation range");if(z>O[w][a])O[w][a]=z;if(!a)continue;let ok=true;for(let f of ordFac[a])if(vs[f[0]][j]+oh[f[0]]<f[1]){ok=false;break;}if(ok&&b[a]+z>G[a])G[a]=b[a]+z;}}
 for(let a=1;a<count;a++){let list=items[a];if(G[a]&&(list.length===0||G[a]>list[list.length-1][1]))list.push([w,G[a]]);
 let e=E[w-1][a];for(let [k,v]of list)e=Math.max(e,v+E[w-k][a]);if(e>1000000)throw Error("denominator valuation range");E[w][a]=e;O[w][a]=Math.max(O[w][a],e-b[a]);}
 if(index.has(w)&&w>=5){let a=index.get(w),eligible=O[Math.floor(w/2)][a]===0,d=Math.max(E[w][a]-b[a],0);if(eligible){let k=BigInt(w)**BigInt(d),weight=0;while(k){if(k&1n){weight++;k-=k%4n===1n?1n:-1n;}k>>=1n;}accepted.push([w,d,weight]);}pairs.push([w,O[Math.floor(w/2)][a],O[w-1][a],E[w][a],b[a]]);}
 }return{N,accepted,pairs};}
function rotating(p,d,y){let m=(1n<<BigInt(p))-1n,fac=1n;for(let i=2;i<p;i++)fac=fac*BigInt(i)%m;let z=BigInt(p)**BigInt(d),k=0;while(z){if(z%2n){k++;z-=z%4n===1n?1n:-1n}z/=2n}let c=fac*BigInt(y===2?1:(p+1)*(p+2)/2-y)%m*BigInt(p)**BigInt(d)%m,best=0,arg=0;const tab=Array.from({length:16},(_,i)=>i.toString(2).replace(/0/g,'').length);for(let h=1;h<p;h++){let w=(((1n<<BigInt(h))-1n)*c%m),t=w&(m^(((w<<1n)&m)|(w>>BigInt(p-1)))),runs=0;for(let a of t.toString(16))runs+=tab[parseInt(a,16)];if(runs>best){best=runs;arg=h}}return {p,d,k,arg,best};}
function verify(){
 const vals=valuationSieve(2500),gcd=(a,b)=>b?gcd(b,a%b):a,Q=(a,b)=>{let h=gcd(a,b);return[a/h,b/h]},add=(q,r)=>Q(q[0]*r[1]+r[0]*q[1],q[1]*r[1]),sums=[Q(0n,1n),Q(0n,1n),Q(0n,1n)],rows=[];
 for(let [p,d,k] of vals.accepted){let masks=[0,1,2].map(y=>rotating(p,d,y)),r=masks.map(z=>z.best);let chosen=[Math.min(r[0],r[1]),r[2],Math.min(...r)],q=BigInt(Math.min(p,64)),P=BigInt(p);
 for(let j=0;j<3;j++)sums[j]=add(sums[j],Q(BigInt(chosen[j])*(256n*P*q+q*q),16384n*P*BigInt(k)));rows.push({p,d,k,rotations:masks.map(z=>[z.arg,z.best])});}
 // Reconstruct literal shifted moments, including every zero-prefix case.
 let cases=0,gapBits=0;const moment=(ds,d,mod)=>{let e=[1n];for(let i of ds){let a=1n<<BigInt(i);e.push(0n);for(let j=e.length-1;j>0;j--)e[j]=(e[j]+a*e[j-1])%mod;}let w=0n,c=1n;for(let j=0;j<e.length;j++){w+=e[j]*c;c*=BigInt(d+j);}return w%mod;};
 for(let R=3;R<=8;R++){let M=1<<R,mod=1n<<BigInt(3*R);
 for(let t=0;t<M;t++){let T=[R];for(let i=0;i<R;i++)if((t>>i)&1)T.push(2*R+i);let target=moment(T,3,mod),S=[];for(let i=1;i<3*R;i++){let b=1n<<BigInt(i);if((moment(S,1,mod)-target)&b)S.push(i);}
 let a=S.filter(j=>j<2*R);if(a.length!==2||a[0]!==R||a[1]!==R+1)throw Error('initial prefix');let y=S.filter(j=>j>=2*R).reduce((z,j)=>z+(1<<(j-2*R)),0);
 if(y!==((3*t-4)%M+M)%M)throw Error('second word');for(let j=2;j<R;j++){if(t%2**(j+1)===0){if(!((y>>j)&1))throw Error('gap');gapBits++;}}cases++;}}
 for(let [a,b] of sums)if(2n*a<=1517n*b)throw Error('39R margin');return{eligible:rows.length,prefixLengthDivisor:64,secondExceptionalOccupied:sums[0].join('/'),singleInitialMarkFollowedByGap:sums[1].join('/'),jointOccupancy:sums[2].join('/'),literalMomentReconstructions:cases,emptyPrefixForcedBits:gapBits,rows};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verify(),null,2));