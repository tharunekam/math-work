function experiment(){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
 const norm=([x,y])=>x*x+y*y, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], dot=([x,y],[u,v])=>x*u+y*v, sub=([x,y],[u,v])=>[x-u,y-v], key=z=>z.join(",");
 const product=xs=>xs.reduce((a,b)=>a*b,1n);
 function prime(p){for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>1}
 function gp(p){if(!prime(p)||p%4!==1)throw Error("not split prime "+p);for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("gp")}
 function tags(s,t,control){let all=[[]];for(let i=0;i<s;i++)all=all.flatMap(a=>[-1,0,1].map(x=>[...a,x]));const wt=a=>a.filter(x=>x!==0).length;let sparse=all.filter(a=>wt(a)<=t);return control?all.sort((a,b)=>wt(b)-wt(a)||a.join(",").localeCompare(b.join(","))).slice(0,sparse.length):sparse}
 function mask(ps,r,t,control){let pp=ps.map(BigInt),P=product(pp.map(p=>p*p)),gs=ps.map(gp);let words=tags(ps.length,t,control),points=[],seen=new Set();for(let w of words){let z=[1n,0n];for(let j=0;j<w.length;j++){let [a,b]=gs[j],p=pp[j],g=w[j]===0?[p,0n]:mul([a,BigInt(w[j])*b],[a,BigInt(w[j])*b]);z=mul(z,g)}for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++)if(x*x+y*y>0&&x*x+y*y<=r*r){let v=mul(z,[BigInt(x),BigInt(y)]),k=key(v);if(seen.has(k))throw Error("duplicate tag");seen.add(k);let content=gcd(...v),res=P/gcd(P,content*content),expect=product(pp.map((p,j)=>w[j]===0?1n:p*p));if(res!==expect||norm(v)!==P*BigInt(x*x+y*y))throw Error("tag content");points.push({v,w,res})}}return {P,points,pp,words:words.length}}
 const cases=[
 [[5,101],[13,109],2,1],
 [[13,101,1009],[17,109,1013],3,1],
 [[13,101,1009],[17,109,1013],2,2],
 [[29,101,1009,10009],[37,109,1013,10037],3,1],
 [[29,101,1009,10009],[37,109,1013,10037],2,2],
 [[29,37,101,113,1009,1013],[41,53,109,137,1021,1033],3,1],
 [[29,37,101,113,1009,1013,10009,10037],[41,53,109,137,1021,1033,10061,10069],2,1],
 [[29,37,101,113,1009,1013,10009,10037],[41,53,109,137,1021,1033,10061,10069],4,1]
 ];
 let results=[];
 for(let [ps,qs,r,t] of cases){for(let control of [false,true]){
 let a=mask(ps,r,t,control),b=mask(qs,r,t,control),P=a.P,Q=b.P,A=a.points,B=b.points,n=A.length;
 if(n!==B.length)throw Error("balance");
 const raw=(x,c)=>x.v.map(v=>v*c);
 let ar=A.map(x=>raw(x,Q)),br=B.map(x=>raw(x,P)),setA=new Set(ar.map(key));if(br.some(z=>setA.has(key(z))))throw Error("not disjoint");
 let palette=new Set(),rawPalette=new Set(),g=0n,fsA=[],fsB=B.map(()=>new Map());
 let maxRes=[...A,...B].reduce((m,x)=>x.res>m?x.res:m,1n),W=Math.log(Number(P>Q?P:Q)),L=Math.log(Number(maxRes));
 for(let i=0;i<n;i++){let f=new Map();for(let j=0;j<n;j++){let x=A[i].v,y=B[j].v;
 let l=Q*(norm(x)/P)+P*(norm(y)/Q)-2n*dot(x,y),actual=norm(sub(ar[i],br[j]));
 if(l<=0n||actual!==P*Q*l)throw Error("bad actual norm");
 palette.add(l);rawPalette.add(actual);g=gcd(g,l);
 if(!f.has(l))f.set(l,[]);f.get(l).push(j);
 let f2=fsB[j];if(!f2.has(l))f2.set(l,[]);f2.get(l).push(i);
 }fsA.push(f)}
 if(palette.size!==rawPalette.size)throw Error("palette mismatch");
 let maxFiber=0,maxResidualFiber=0,maxPins=0,maxResidualMin=Infinity,certs=0,cliques=0,radial=0,maxResidualRadial=0;
 for(let [U,V,PU,QV,pp,fs] of [[A,B,P,Q,b.pp,fsA],[B,A,Q,P,a.pp,fsB]]){
 for(let i=0;i<n;i++){let pin=U[i],f=fs[i],pinMax=0,hasRadial=false;for(let F of f.values()){
 let m=F.length;pinMax=Math.max(pinMax,m);if(m<2)continue;
 let dprod=1n,sprod=1n,nt=BigInt(m*(m-1)/2);let rad=new Set(F.map(j=>norm(V[j].v)));if(rad.size>1)hasRadial=true;
 for(let j=0;j<m;j++)for(let k=j+1;k<m;k++){let x=V[F[j]],y=V[F[k]],D=product(pp.map((p,l)=>p**BigInt(Math.abs(x.w[l]-y.w[l])))),s=norm(sub(x.v,y.v));if(s%(pin.res*(QV/D))!==0n)throw Error("secant");certs++;dprod*=D;sprod*=s}
 if(sprod>BigInt(m)**BigInt(m)*(QV*BigInt(r*r))**nt||dprod*sprod<(pin.res*QV)**nt)throw Error("vandermonde");
 cliques++;
 if(pin.res===maxRes){let rhs=L+2*(m-1)*Math.log(r)+2*Math.log(m),lhs=m*L*L/(2*W);if(lhs>rhs+1e-8)throw Error("maximum content inequality")}
 }
 maxFiber=Math.max(maxFiber,pinMax);radial+=Number(hasRadial);if(pin.res===maxRes){maxPins++;maxResidualFiber=Math.max(maxResidualFiber,pinMax);maxResidualMin=Math.min(maxResidualMin,pinMax);maxResidualRadial+=Number(hasRadial)}
 }}
 if(!maxPins)throw Error("no max pin");
 results.push({ps,qs,r,t,control,n,tags:a.words,K:palette.size,edges:n*n,spectrum_gcd:g.toString(),subperiod:BigInt(r*r)<P&&BigInt(r*r)<Q,max_residual:maxRes.toString(),log_ratio:L/W,maxFiber,maxResidualFiber,maxResidualMin,maxPins,radial,maxResidualRadial,certs,cliques})
 }}
 return results
}
console.log(JSON.stringify(experiment(),null,2));
