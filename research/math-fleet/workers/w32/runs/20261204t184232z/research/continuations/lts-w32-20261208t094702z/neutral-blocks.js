function neutralExtension(r){
 const A=(x,s)=>{if(!x)throw Error(s)},abs=x=>x<0n?-x:x,mod=(x,p)=>(x%p+p)%p,N=z=>z[0]*z[0]+z[1]*z[1],dot=(a,b)=>a[0]*b[0]+a[1]*b[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=z=>[z[0],-z[1]],sq=z=>mul(z,z),scale=(a,t)=>a.map(x=>x*t),prod=xs=>xs.reduce((a,b)=>a*b,1n),gm=xs=>xs.reduce(mul,[1n,0n]),ori=(z,s)=>s===1?z:conj(z);
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 function inv(a,p){a=mod(a,p);let b=p,x=1n,y=0n;while(b){const k=a/b;[a,b]=[b,a-k*b];[x,y]=[y,x-k*y]}A(a===1n,"inverse");return mod(x,p)}
 function pow(a,e,p){let v=1n;while(e){if(e&1n)v=v*a%p;a=a*a%p;e>>=1n}return v}
 const P=BigInt(r.P),P2=P*P,I=BigInt(r.I),piP=r.piP.map(BigInt),W=r.W.map(x=>x.map(BigInt)),V=r.V.map(xs=>xs.map(x=>x.map(BigInt))),J=r.J.map(x=>x.map(BigInt)),w0=r.w0.map(BigInt);
 const neutral=[[[14n,P2],[36n,P2],[66n,P2],[104n,P2]],[[3n,20n*P2],[11n,20n*P2],[49n,20n*P2],[117n,20n*P2]]];
 const cert={"2":[1,[]],"3":[2,["2"]],"7":[3,["2","3"]],"5":[2,["2","2"]],"41":[6,["2","2","2","5"]],"92251":[2,["2","3","3","5","5","5","41"]],"11":[2,["2","5"]],"17":[3,["2","2","2","2"]],"103":[5,["2","3","17"]],"1031":[14,["2","5","103"]],"29":[2,["2","2","7"]],"2089":[7,["2","2","2","3","3","29"]],"94765397":[2,["2","2","11","1031","2089"]],"10036048629166757":[2,["2","2","7","41","92251","94765397"]],"71":[7,["2","5","7"]],"13633":[5,["2","2","2","2","2","2","3","71"]],"193":[5,["2","2","2","2","2","2","3"]],"416881":[14,["2","2","2","2","3","3","3","5","193"]],"613":[2,["2","2","3","3","17"]],"6131":[2,["2","5","613"]],"12263":[5,["2","6131"]],"10036048629167857":[10,["2","2","2","2","3","3","13633","416881","12263"]],"23":[5,["2","11"]],"47":[5,["2","23"]],"59":[2,["2","29"]],"1063":[3,["2","3","3","59"]],"2311":[3,["2","3","5","7","11"]],"10036048629170917":[13,["2","2","3","3","3","3","11","29","29","29","47","1063","2311"]],"13":[2,["2","2","3"]],"43":[3,["2","3","7"]],"431":[7,["2","5","43"]],"3449":[3,["2","2","2","431"]],"19":[2,["2","3","3"]],"191":[19,["2","5","19"]],"37":[2,["2","2","3","3"]],"137":[3,["2","2","2","17"]],"10139":[2,["2","37","137"]],"6994814989":[2,["2","2","3","7","43","191","10139"]],"10036048629177377":[3,["2","2","2","2","2","13","3449","6994814989"]],"571":[3,["2","3","5","19"]],"20011":[12,["2","3","5","23","29"]],"67":[2,["2","3","11"]],"313":[10,["2","2","2","3","13"]],"1879":[6,["2","3","313"]],"861108121":[28,["2","2","2","3","3","5","19","67","1879"]],"4014419451666624409":[11,["2","2","2","3","17","571","20011","861108121"]],"79":[3,["2","3","13"]],"929":[3,["2","2","2","2","2","29"]],"7433":[3,["2","2","2","929"]],"83":[2,["2","41"]],"499":[7,["2","3","83"]],"1997":[2,["2","2","499"]],"8009":[3,["2","2","2","7","11","13"]],"95963839":[3,["2","3","1997","8009"]],"4014419451666624521":[3,["2","2","2","5","13","79","137","7433","95963839"]],"89":[3,["2","2","2","11"]],"179":[2,["2","89"]],"359":[7,["2","179"]],"719":[11,["2","359"]],"1439":[7,["2","719"]],"215851":[12,["2","3","5","5","1439"]],"4789":[2,["2","2","3","3","7","19"]],"33023":[5,["2","11","19","79"]],"204817318962583":[3,["2","3","215851","4789","33023"]],"4014419451666626801":[3,["2","2","2","2","5","5","7","7","204817318962583"]],"307":[5,["2","3","3","17"]],"1559":[19,["2","19","41"]],"3119":[7,["2","1559"]],"1100321":[3,["2","2","2","2","2","5","13","23","23"]],"79379":[2,["2","13","43","71"]],"158759":[23,["2","79379"]],"4014419451666638089":[14,["2","2","2","3","307","3119","1100321","158759"]]};
 const seen=new Set();function verify(n){if(seen.has(String(n)))return;const c=cert[String(n)];A(c,"certificate node");if(n===2n){A(c[1].length===0,"base")}else{const f=c[1].map(BigInt),a=BigInt(c[0]);A(prod(f)===n-1n&&f.every(p=>p<n),"factorization");for(const p of new Set(f))verify(p);A(pow(a,n-1n,n)===1n&&[...new Set(f)].every(p=>gcd(pow(a,(n-1n)/p,n)-1n,n)===1n),"Lucas witness")}seen.add(String(n))}
 for(const w of neutral.flat()){verify(N(w));A(w[1]%P2===0n&&w[0]%P!==0n,"neutral phase")}
 const F=[piP,...W,...V.flat(),...J,w0,...neutral.flat()],ps=F.map(N),q=prod(ps),Q=q/P,a=scale(piP,Q),M0=prod(W.map(N)),p0=N(w0);A(new Set(ps.map(String)).size===F.length,"distinct rational primes");
 const oldC=r.C.map(BigInt),CQ=scale(piP,inv(P,Q)).map(x=>mod(x,Q)),C=CQ.map((x,k)=>x+Q*mod((oldC[k]-x)*inv(Q,P),P));
 function round(x,d){let t=x/d,e=x%d;return t+(2n*e>d?1n:2n*e< -d?-1n:0n)}
 function gdiv(z,w){const v=mul(z,conj(w)),n=N(w);return v.every(x=>x%n===0n)}
 const masks=Array.from({length:16},(_,i)=>Array.from({length:4},(_,k)=>i&(1<<k)?1:-1));
 function leafPoint(S,d,miss,group){const z=[a[0]+d[0],a[1]+d[1]],L=gm(F.map((w,k)=>S[k]===0?[ps[k],0n]:ori(w,S[k]))),L2=sq(L),target=scale(C,q),den=N(L2),t=mul(target,conj(L2)).map(x=>round(x,den)),z2=target.map((x,i)=>x-mul(L2,t)[i]);
 A(z.every((v,i)=>v===z2[i]),"independent nearest-coset reconstruction");
 for(let k=0;k<F.length;k++){const u=gdiv(z,F[k]),v=gdiv(z,conj(F[k]));A(u===(S[k]>=0)&&v===(S[k]<=0),"strict word")}
 A(N(z)*P*P<=q*q*(M0+101n)**2n&&N(d)===(Q*(miss===-1?M0:M0/N(W[miss])))**2n,"height and radius");return {z,S,d,miss,group,norm:N(z)}}
 const bases=[];
 for(let miss=-1;miss<3;miss++)for(let j=0;j<3;j++){if(miss>=0&&miss!==j)continue;for(const s of [-1,1]){
  const signs=[0,0,0];signs[j]=s;const opts=signs.map((v,k)=>masks.filter(m=>m.filter(x=>x===1).length===2-v*(k===miss?1:2))),comb=[];
  for(const x of opts[0])for(const y of opts[1])for(const z of opts[2])comb.push([x,y,z]);
  const adj=J.map((_,k)=>k===miss?-1:1);
  for(const k of [0,comb.length-1,Math.floor(comb.length/3),Math.floor(2*comb.length/3)]){const ms=comb[k],wf=W.map((w,l)=>signs[l]===0?[N(w)**2n,0n]:gm(Array.from({length:l===miss?2:4},()=>ori(w,signs[l])))),d=gm([...wf,...V.flatMap((v,l)=>v.map((w,i)=>sq(ori(w,ms[l][i])))),...J.map((w,l)=>sq(ori(w,adj[l]))),sq(w0)]);
   bases.push({S:[-1,...signs,...ms.flat(),...adj,1],d,miss,rank:[0,comb.length-1].includes(k)?0:1});
  }
 }}
 A(bases.length===48,"base mask selection");
 const center={z:a,S:[1,...Array(F.length-1).fill(0)],d:[0n,0n],miss:-2,group:null,norm:N(a)};
 const cases=[];
 for(const rank of [0,1]){const X=[],Y=[];for(const b of bases){if(rank===0&&b.rank!==0)continue;for(let i=0;i<4;i++)for(let j=0;j<4;j++){const ns=neutral.map((_,k)=>Array.from({length:4},(_,l)=>l===(k===0?i:j)?-1:1)),d=mul(b.d,gm(neutral.flatMap((g,k)=>g.map((w,l)=>sq(ori(w,ns[k][l])))))),z=leafPoint([...b.S,...ns.flat()],d,b.miss,[i,j]);(i<2?X:Y).push(z)}}
  const dropped=X.shift();X.unshift(center);const n=X.length;A(n===Y.length&&n===192*(rank+1),"balanced counts");A(new Set([...X,...Y].map(x=>x.z.join(","))).size===2*n,"all distinct");
  const pal=new Set(),rows=[...X,...Y].map(()=>new Set());let G=0n,checks=0,minCovered=[3,4,4],minWeight=[Infinity,Infinity,Infinity],central=new Map();
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const a=X[i],b=Y[j],d=N([a.z[0]-b.z[0],a.z[1]-b.z[1]]),replay=a.norm+b.norm-2n*dot(a.z,b.z);A(d===replay&&d>0n,"independent actual mixed norm");pal.add(d);G=gcd(G,d);rows[i].add(d);rows[n+j].add(d);if(i===0)central.set(d,(central.get(d)||0)+1);
   let cov=[0,0,0],weight=[0,0,0];for(let k=0;k<F.length;k++){const p=ps[k],op=a.S[k]*b.S[k]===-1;A(op?d%p!==0n:d%(p*p)===0n,"mixed actual valuation");checks++;const block=k>=20?1+Math.floor((k-20)/4):k>=1&&k<=3?0:-1;if(block>=0&&!op){cov[block]++;weight[block]+=Math.log(Number(p))/Number(p)}}
   for(let k=0;k<3;k++){minCovered[k]=Math.min(minCovered[k],cov[k]);minWeight[k]=Math.min(minWeight[k],weight[k])}
  }
  A(G===p0*p0&&rows[0].size===4&&rows.slice(1).every(x=>x.size===n),"primitive spectrum and all noncentral pins injective");A(minCovered[1]>=2&&minCovered[2]>=2,"actual per-block coverage");
  // Integer normalization by anchor square, exact independent palette recount on normalized coordinates.
  const anchor2=sq(w0),den=N(anchor2),normalized=[...X,...Y].map(p=>{const v=mul(p.d,conj(anchor2));A(v.every(x=>x%den===0n),"integral normalization");return v.map(x=>x/den)});
  const normPal=new Set();let ng=0n;for(let i=0;i<n;i++)for(let j=n;j<2*n;j++){const a=normalized[i],b=normalized[j],d=N(a)+N(b)-2n*dot(a,b);A(pal.has(d*G),"normalized exact label");normPal.add(d);ng=gcd(ng,d)}
  A(normPal.size===pal.size&&ng===1n,"normalized primitive mixed palette");
  cases.push({n,K:pal.size,G,normalizedGcd:ng,completePairs:n*n,primeChecks:checks,minCovered,minWeight,centralFibers:[...central.values()].sort((a,b)=>a-b),uniquePins:rows.slice(1).length,dropped:{S:dropped.S,miss:dropped.miss}});
 }
 return {kind:"structured balanced variable-wildcard masks with two separated neutral groups; research only",P,q,Q,C,neutral,neutralNorms:neutral.map(g=>g.map(N)),heightNumerator:M0+101n,normalizedHeightNumerator:M0,certificateNodes:seen.size,certificates:cert,cases};
}
const fs=require('fs');console.log(JSON.stringify(neutralExtension(JSON.parse(fs.readFileSync(process.argv[2]||'multi-shell.json','utf8'))),(k,v)=>typeof v==='bigint'?v.toString():v,2));
