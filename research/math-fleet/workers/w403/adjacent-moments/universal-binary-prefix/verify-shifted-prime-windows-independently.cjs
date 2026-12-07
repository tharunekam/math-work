'use strict';
function directCheck(targets,N){
 const deps=new Set([2]),factor=n=>{let fs=[];for(let i=2;i*i<=n;i++)if(n%i===0){let e=0;while(n%i===0){n/=i;e++;}fs.push([i,e]);}if(n>1)fs.push([n,1]);return fs;};
 let meta={};function visit(l){if(meta[l])return;if(l===2){meta[l]={d:1,fac:[],b:0};return;}let z=1,d=0;do{z=2*z%l;d++;}while(z!==1);let fs=factor(d),x=(1n<<BigInt(d))-1n,b=0;while(x%BigInt(l)===0n){x/=BigInt(l);b++;}meta[l]={d,fac:fs,b};for(let [q]of fs){deps.add(q);visit(q);}}
 visit(2);for(let l of targets){deps.add(l);visit(l);}const pd=[...deps].sort((a,b)=>a-b),V={},D={},G={},U={};
 for(let l of pd){V[l]=new Uint16Array(N+1);D[l]=new Uint32Array(N+1);G[l]=new Uint32Array(N+1);U[l]=new Uint32Array(N+1);for(let k=l;k<=N;k+=l)V[l][k]=1+V[l][k/l];}
 for(let w=2;w<=N;w++){let div=[];for(let j=2;j<=w;j++)if(w%j===0)div.push([j,w/j]);
 for(let l of pd){let e=0,u=U[l][w-1],z=meta[l];for(let [j,h]of div){let m=V[l][j]+U[l][h];if(m>u)u=m;
 if(l>2&&z.fac.every(([q,a])=>V[q][j]+U[q][h]>=a))e=Math.max(e,z.b+m);}
 G[l][w]=e;let den=D[l][w-1];if(l>2){for(let k=2;k<=w;k++)if(G[l][k])den=Math.max(den,D[l][w-k]+G[l][k]);}
 D[l][w]=den;U[l][w]=Math.max(u,den-z.b);if(Math.max(u,den)>1000000)throw Error('direct range');}}
 return{D,U,meta};}

function verify(data){
 const ps=[...new Set(data.bands.flatMap(q=>q.rows.map(z=>z[0])))],Dmax=Math.max(...data.bands.flatMap(q=>q.rows.map(z=>z[2]))),{D,U,meta}=directCheck(ps,Dmax);
 const gcd=(a,b)=>b?gcd(b,a%b):a;let assertions=0,endpointTests=0,carryTests=0;
 const ledger=new Map();
 for(const z of data.bands){let a=0n,b=1n,prev=0;for(let [p,d,w,k,h,t]of z.rows){if(p<=prev)throw Error('duplicate order');prev=p;
 const checkW=p+Math.ceil((p*z.numerator+Math.min(p,64))/64)-1;if(w!==checkW||w>=2*p||U[p][Math.floor(w/2)]!==0||d!==Math.max(0,D[p][w]-meta[p].b))throw Error('period bound');
 const key=[p,d,k,h,t].join(':');if(!ledger.has(key)){let v=BigInt(p)**BigInt(d),nWeight=0;while(v>0n){if((v&1n)===0n)v/=2n;else{nWeight++;v=(v+(v%4n===3n?1n:-1n))/2n}}if(nWeight!==k)throw Error('signed shifts');
 let modulus=(1n<<BigInt(p))-1n,c=BigInt(p*(p+3)/2)*BigInt(p)**BigInt(d);for(let n=2;n<p;n++)c=c*BigInt(n)%modulus;
 let str=(((1n<<BigInt(h))-1n)*c%modulus).toString(2).padStart(p,'0'),runs=0;for(let j=0;j<p;j++)if(str[j]==='0'&&str[(j+1)%p]==='1')runs++;if(runs!==t)throw Error('rotation');ledger.set(key,1);}
 const q=BigInt(Math.min(p,64)),P=BigInt(p),numer=BigInt(t)*(2n*P*q*BigInt(63+z.numerator)+q*q),denom=16384n*P*BigInt(k);
 a=a*denom+numer*b;b*=denom;let g=gcd(a,b);a/=g;b/=g;assertions++;}
 if(a+'/'+b!==z.area) throw Error('exact area');}
 // Independent local endpoint check. A factor of weight >p has an extra shift >=R.
 // Summing completed run endpoints modulo 2^p-1 is zero; an active run gives -1.
 for(let R=4;R<=10;R++){let M=2**R;for(let x=1;x<M;x+=2){const y=3*x%M;
 for(let p of [3,5,7]){let mod=(1<<p)-1;for(let m of [x,y]){let events=[];for(let i=0;i<=R;i++){let b=i<R?(m>>i)&1:0,v=i>0?(m>>(i-1))&1:0;if(b!==v)events.push([p*i,v-b]);}
 let residue=0,e=0;for(let j=0;j<=p*R;j++){while(e<events.length&&events[e][0]===j){residue+=events[e++][1];}if((residue+(((m>>Math.floor(j/p))&1))+mod)%mod!==0)throw Error('partial class');endpointTests++;}
 for(let g=0;g<R;g++){let b=0;for(let i=0;i<g;i++)b+=(m>>i)&1;for(let D of [R,R+1,2*R+3]){let exceptional=0;for(let j=p*g;j<p*g+R;j++){let i=Math.floor((j-D)/p);if(i>=g)throw Error('noncausal');if(i>=0&&(m>>i&1))exceptional++;}if(exceptional>p*b)throw Error('population');carryTests++;}}}
 }}}
 const last=data.cutoffs.at(-1);if(last.area!=='76995444317291/1312149553152'||last.guaranteedPhysicalSpan!==11)throw Error('last band');
 return{verifiedBands:data.bands.length,distinctPrimes:ps.length,largestActualWeight:Dmax,admissiblePrimeBandRows:assertions,distinctRotations:ledger.size,literalPartialSpreadSites:endpointTests,delayedPhasePopulationChecks:carryTests,worstBandArea:last.area};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verify(require('./shifted-prime-windows-check.json')),null,2));
