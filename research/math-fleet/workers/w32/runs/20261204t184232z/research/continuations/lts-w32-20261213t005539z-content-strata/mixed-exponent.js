function mixedExperiment(){
 const abs=x=>x<0n?-x:x,norm=([x,y])=>x*x+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sub=([x,y],[u,v])=>[x-u,y-v],dot=([x,y],[u,v])=>x*u+y*v,key=z=>z.join(",");
 const pow=(z,k)=>{let a=[1n,0n];for(let i=0;i<k;i++)a=mul(a,z);return a};
 const gcd=(x,y)=>{let a=abs(x),b=abs(y);while(b)[a,b]=[b,a%b];return a};
 const prod=a=>a.reduce((s,x)=>s*x,1n);
 function gp(p){for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("not split")}
 function valuation(z,g){let [x,y]=z,[a,b]=g,p=norm(g),v=0;while((a*x+b*y)%p===0n&&(a*y-b*x)%p===0n){[x,y]=[(a*x+b*y)/p,(a*y-b*x)/p];v++}return v}
 function modulus(F){return prod(F.map(([p,k])=>BigInt(p)**BigInt(k)))}
 function candidates(F,h,limit){let P=modulus(F),base=[[1n,0n]];for(let [p,k] of F){let opts;if(p===2)opts=[pow([1n,1n],k)];else if(p%4===3)opts=[[BigInt(p)**BigInt(Math.ceil(k/2)),0n]];else{let pi=gp(p),bar=[pi[0],-pi[1]];opts=Array.from({length:k+1},(_,a)=>mul(pow(pi,a),pow(bar,k-a)));if(k%2)opts.push([BigInt(p)**BigInt((k+1)/2),0n])}base=base.flatMap(z=>opts.map(o=>mul(z,o)))}let seen=new Map();for(let z of base)for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++)if(x*x+y*y>0&&x*x+y*y<=h*h){let v=mul(z,[BigInt(x),BigInt(y)]),n=norm(v);if(n%P!==0n)throw Error("norm");if(n>=P*limit)continue;let units=[v,[-v[1],v[0]],[-v[0],-v[1]],[v[1],-v[0]]];let k=units.map(key).sort()[0];seen.set(k,units)}return [...seen.entries()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0).map(x=>x[1])}
 function shuffled(xs,seed){let a=xs.slice(),s=seed>>>0;for(let i=a.length-1;i>0;i--){s=(Math.imul(s,1664525)+1013904223)>>>0;let j=s%(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
 function tag(v,F,P){let g=gcd(...v),R=P/gcd(P,g*g),tags=[];for(let [p,k] of F){if(p%4!==1)continue;let pi=gp(p),bar=[pi[0],-pi[1]],a=valuation(v,pi),b=valuation(v,bar);if(a+b<k)throw Error("factor tag");let a2=Math.max(0,2*(k-b),Math.min(2*k,2*a,k));let e=Math.abs(a2-k),vp=0,gg=g;while(gg%BigInt(p)===0n){gg/=BigInt(p);vp++}if(e!==Math.max(0,k-2*vp))throw Error("central projection");tags.push({p,k,a2,a,b})}return {v,R,tags}}
 const cases=[
 [[[2,1],[5,3]],[[3,2],[13,3]],2],
 [[[2,3],[5,3],[101,1]],[[3,2],[13,3],[109,1]],1],
 [[[7,3],[17,3]],[[11,3],[29,3]],2],
 [[[2,5],[3,3],[5,3]],[[7,3],[13,3],[17,1]],1],
 [[[3,4],[5,3],[101,2]],[[7,2],[13,3],[109,2]],2],
 [[[2,1],[17,2],[29,1]],[[3,2],[37,2],[41,1]],2],
 [[[5,1],[101,1],[1009,1]],[[13,1],[109,1],[1013,1]],1],
 [[[2,3],[3,2],[29,3],[1009,1]],[[7,3],[37,3],[1013,1]],2]
 ];
 let rows=[];
 for(let [F,G,h] of cases){let P=modulus(F),Q=modulus(G),lim=P<Q?P:Q;if(gcd(P,Q)!==1n)throw Error("moduli");
 let C=candidates(F,h,lim),D=candidates(G,h,lim),s=Math.min(C.length,D.length,96);
 let A=shuffled(C,12345).slice(0,s).flat().map(v=>tag(v,F,P)),B=shuffled(D,67890).slice(0,s).flat().map(v=>tag(v,G,Q)),n=A.length;
 if(n!==B.length||n===0)throw Error("balance");
 let r2=[...A.map(x=>norm(x.v)/P),...B.map(x=>norm(x.v)/Q)].reduce((a,b)=>a>b?a:b,0n);
 let M=[...A,...B].reduce((a,b)=>a>b.R?a:b.R,1n),W=Math.log(Number(P>Q?P:Q)),L=Math.log(Number(M));
 const Aphys=A.map(x=>x.v.map(z=>z*Q)),Bphys=B.map(x=>x.v.map(z=>z*P)),setA=new Set(Aphys.map(key));if(Bphys.some(x=>setA.has(key(x))))throw Error("disjoint");
 let palette=new Set(),raw=new Set(),fsA=[],fsB=B.map(()=>new Map()),Gcd=0n;
 for(let i=0;i<n;i++){let f=new Map();for(let j=0;j<n;j++){
 let x=A[i].v,y=B[j].v,z=Q*(norm(x)/P)+P*(norm(y)/Q)-2n*dot(x,y),a=norm(sub(Aphys[i],Bphys[j]));
 if(a!==P*Q*z||z<=0n)throw Error("actual mixed norm");
 palette.add(z);raw.add(a);Gcd=gcd(Gcd,z);
 if(!f.has(z))f.set(z,[]);f.get(z).push(j);let c=fsB[j];if(!c.has(z))c.set(z,[]);c.get(z).push(i);
 }fsA.push(f)}
 let pairs=0,halfPairs=0,cliques=0,loss2=0,maxFiber=0,maxPinFiber=0,halfPoints=[...A,...B].filter(x=>x.tags.some(t=>t.a2%2!==0)).length,radialPins=0;
 for(let [U,V,PU,QV,fs] of [[A,B,P,Q,fsA],[B,A,Q,P,fsB]])for(let i=0;i<n;i++){let pin=U[i],Pstar=pin.R/gcd(pin.R,2n),max=0,radial=false;
 if(pin.R%4n===0n)throw Error("ramified residual");
 for(let F0 of fs[i].values()){let m=F0.length;max=Math.max(max,m);if(m<2)continue;
 if(new Set(F0.map(j=>norm(V[j].v))).size>1)radial=true;
 let dp2=1n,sp=1n,t=BigInt(m*(m-1)/2);
 for(let j=0;j<m;j++)for(let k=j+1;k<m;k++){let x=V[F0[j]],y=V[F0[k]],D2=prod(x.tags.map((a,l)=>BigInt(a.p)**BigInt(Math.abs(a.a2-y.tags[l].a2)))),sec=norm(sub(x.v,y.v));
 if(sec%Pstar!==0n||D2*sec*sec<(Pstar*QV)**2n)throw Error("half-tag secant inequality");
 if(x.tags.some((a,l)=>Math.abs(a.a2-y.tags[l].a2)%2))halfPairs++;
 if(sec%pin.R!==0n)loss2++;
 dp2*=D2;sp*=sec;pairs++;
 }if(sp>BigInt(m)**BigInt(m)*(QV*r2)**t||dp2*sp*sp<(Pstar*QV)**(2n*t))throw Error("clique product");
 if(pin.R===M&&m*L*L/(2*W)>L+(m-1)*(Math.log(Number(r2))+Math.log(2))+2*Math.log(m)+1e-8)throw Error("extended log inequality");
 cliques++;
 }maxFiber=Math.max(maxFiber,max);if(pin.R===M)maxPinFiber=Math.max(maxPinFiber,max);radialPins+=Number(radial)}
 rows.push({F,G,h,n,edges:n*n,K:palette.size,raw_K:raw.size,gcd:Gcd.toString(),r2:r2.toString(),subperiod:r2<lim,halfPoints,pairs,halfPairs,cliques,loss2,maxFiber,maxPinFiber,radialPins})
 }
 // Sharp factor-two loss: P=2,Q=1, alpha=1+i; beta=i, beta'=1+i.
 const a=[1n,1n],b=[0n,1n],c=[1n,1n];if(norm(sub(a,b.map(x=>2n*x)))!==norm(sub(a,c.map(x=>2n*x)))||norm(sub(b,c))!==1n)throw Error("sharp 2");
 return rows
}
console.log(JSON.stringify(mixedExperiment(),null,2));
