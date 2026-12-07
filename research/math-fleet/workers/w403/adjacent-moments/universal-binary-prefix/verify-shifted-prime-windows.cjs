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
 }return {bands:Array.from({length:63},(_,i)=>{const u=i+1;return{u,rows:pairs.map(([p,,,,bp])=>{const w=p+Math.ceil((p*u+Math.min(p,64))/64)-1;if(w>N||w>=2*p||O[Math.floor(w/2)][index.get(p)])return null;return [p,Math.max(0,E[w][index.get(p)]-bp),w];}).filter(Boolean)};})};}

function rotating(p,d){let m=(1n<<BigInt(p))-1n,fac=1n;for(let i=2;i<p;i++)fac=fac*BigInt(i)%m;let z=BigInt(p)**BigInt(d),k=0;while(z){if(z%2n){k++;z-=z%4n===1n?1n:-1n}z/=2n}let c=fac*BigInt(p*(p+3)/2)%m*BigInt(p)**BigInt(d)%m,best=0,arg=0;const tab=Array.from({length:16},(_,i)=>i.toString(2).replace(/0/g,'').length);for(let h=1;h<p;h++){let w=(((1n<<BigInt(h))-1n)*c%m),t=w&(m^(((w<<1n)&m)|(w>>BigInt(p-1)))),runs=0;for(let a of t.toString(16))runs+=tab[parseInt(a,16)];if(runs>best){best=runs;arg=h}}return {p,d,k,arg,best};}
function result(){
 const N=2500,data=valuationSieve(N),cache=new Map(),all=[];
 const gcd=(a,b)=>b?gcd(b,a%b):a,Q=(a,b)=>{let d=gcd(a,b);return[a/d,b/d]},plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,beta=a=>{let b=1n;while((4n+2n*a[0]/a[1])>=(b+1n)**2n)b++;while((b*b-4n)*a[1]>=2n*a[0])b--;return Number(b)};
 for(const {u,rows} of data.bands){let sum=Q(0n,1n),cert=[];for(let [p,d,w]of rows){let key=p+'_'+d,z=cache.get(key);if(!z){z=rotating(p,d);cache.set(key,z)}let a=BigInt(Math.min(p,64)),P=BigInt(p),U=BigInt(u),r=Q(BigInt(z.best)*(2n*a*P*(63n+U)+a*a),2n*P*BigInt(z.k)*8192n);sum=plus(sum,r);cert.push([p,d,w,z.k,z.arg,z.best]);}all.push({u,sum,cert});}
 let cutoffs=[1,4,8,16,24,32,40,44,48,52,56,60,62,63].map(stop=>{let s=all.slice(0,stop).reduce((a,b)=>cmp(a.sum,b.sum)>0?b:a);return {maximumShiftNumerator:stop,denominator:64,worstBand:s.u,area:s.sum.join('/'),guaranteedPhysicalSpan:beta(s.sum)}});
 if(cutoffs[0].guaranteedPhysicalSpan!==28||cutoffs.find(z=>z.maximumShiftNumerator===32).guaranteedPhysicalSpan!==18||cutoffs.at(-1).guaranteedPhysicalSpan!==11||cutoffs.at(-1).worstBand!==63)throw Error('shifted spans');
 return{maximumWeight:N,numberOfBands:63,cutoffs,bands:all.map(z=>({numerator:z.u,area:z.sum.join('/'),rows:z.cert}))};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(result(),null,2));
