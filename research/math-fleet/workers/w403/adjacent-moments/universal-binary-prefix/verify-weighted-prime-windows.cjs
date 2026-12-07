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
function result(){
 const N=2500,data=valuationSieve(N);
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,Q=(a,b)=>{let t=gcd(a,b);return[a/t,b/t];},add=(u,v)=>Q(u[0]*v[1]+u[1]*v[0],u[1]*v[1]);
 const table=Array.from({length:16},(_,i)=>i.toString(2).replace(/0/g,'').length),pc=x=>[...x.toString(16)].reduce((s,c)=>s+table[parseInt(c,16)],0),run=(w,p,M)=>pc(w&(M^(((w<<1n)&M)|(w>>BigInt(p-1)))));
 let areas=Q(299n,40n),rows=[],reached=[],boundPairs=[[6,1],[8,1],[10,1],[12,1],[15,1],[20,1],[25,1],[28,1]];
 for(let[p,d,k]of data.accepted){if(p<=5)continue;let pp=BigInt(p),n=(1n<<pp)-1n,fac=1n;for(let i=2n;i<pp;i++)fac=fac*i%n;
 let C=fac*pp*((pp+3n)/2n)%n*(pp**BigInt(d))%n,rot=C,best=0,arg=0;for(let h=1;h<p;h++){rot=rot*2n%n;let w=(rot-C+n)%n,v=run(w,p,n);if(v>best){best=v;arg=h;}}
 // An independent character-by-character cyclic transition count at the chosen h.
 let word=((1n<<BigInt(arg))-1n)*C%n,txt=word.toString(2).padStart(p,'0');let real=0;for(let i=0;i<p;i++)if(txt[i]==='1'&&txt[(i+p-1)%p]==='0')real++;if(real!==best)throw Error('cyclic runs');
 let contribution=Q(BigInt(2*p+1)*BigInt(best),4n*pp*BigInt(k));areas=add(areas,contribution);rows.push({p,excess:d,signedWeight:k,selectedRotation:arg,cyclicRuns:best,minimumDensity:Q(BigInt(best),2n*pp*BigInt(k)).join('/')});
 for(let [u,v] of boundPairs){if(reached.some(z=>z.beta===u))continue;let target=Q(BigInt(u*u-4*v*v),BigInt(2*v*v));if(areas[0]*target[1]>areas[1]*target[0])reached.push({beta:u,maximumOrder:p,area:areas.join('/')});}}
 if(rows.length!==38||areas[0]<=407n*areas[1]||reached.length!==boundPairs.length)throw Error('area cutoff');
 // Check single signed power changes cyclic-run count by at most one, modulo 2^L−1.
 let updates=0;for(let L=2;L<=12;L++){let m=(1n<<BigInt(L))-1n;for(let w=0n;w<m;w++){let r=run(w,L,m);
 for(let j=0;j<L;j++){let a=1n<<BigInt(j);for(let z of [(w+a)%m,(w-a+m)%m]){if(Math.abs(run(z,L,m)-r)>1)throw Error('signed run change');updates++;}}}}
 let near=Q(0n,1n),halves=Q(0n,1n);for(let z of rows){let [h,v]=z.minimumDensity.split('/').map(BigInt),p=BigInt(z.p),a=p<64n?p:64n,b=64n;near=add(near,Q(h*(2n*p*a*b+a*a),2n*b*b*v));halves=add(halves,Q(p*h,2n*v));}if(near[0]<=390n*near[1]||halves[0]<=198n*halves[1])throw Error('arbitrary lower word');
 return{firstOneSixtyFourth:near.join('/'),halfDensePrefixArea:halves.join('/'),ordinalLimit:N,numberOfPrimesTested:data.pairs.length,eligibleWithExistingFifth:data.accepted.length,numberOfNewWindows:rows.length,totalRemoteArea:areas.join('/'),integralAreaFloor:Number(areas[0]/areas[1]),firstOrdersForPhysicalSpans:reached,smallCyclicSignedUpdates:updates,rows};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(result(),null,2));
