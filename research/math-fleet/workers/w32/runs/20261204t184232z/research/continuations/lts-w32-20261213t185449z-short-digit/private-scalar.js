function experiment(){
  const cases=[
    ["pair",["R2","T3"],[[17,1009],[29,10037]],1],
    ["mixed3",["R2","R3","T4"],[[17],[1009],[10037]],1],
    ["mixed4",["R2","R3","T3","T4"],[[17],[29],[1009],[10037]],1],
    ["mixed4-separated",["R2","R3","T3","T4"],[[17,1013],[29,10009],[1009,10037],[37,10061]],1],
    ["strip4",["T3","T3","T3","T3"],[[17],[29],[1009],[10037]],1],
    ["square3",["R3","R3","T3"],[[17],[1009],[10037]],1],
    ["square4",["R4","R4","T3"],[[37],[1009],[10037]],1],
    ["square5",["R5","R5","T3"],[[73],[1009],[10037]],1],
    ["five",["R2","R2","R2","R2","T3"],[[17],[29],[37],[1009],[10037]],1],
    ["variable-strip",["T3","T8","T4"],[[17],[53],[10037]],1],
    ["mixed4-half",["R2","R3","T3","T4"],[[17],[29],[1009],[10037]],2],
    ["mixed4-quarter",["R2","R3","T3","T4"],[[17],[29],[1009],[10037]],4],
    ["square4-half",["R4","R4","T3"],[[37],[1009],[10037]],2],
    ["square5-quarter",["R5","R5","T3"],[[73],[1009],[10037]],4]
  ];
  function assert(x,msg){if(!x)throw Error(msg);}
  function gcd(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
  function mod(a,b){return (a%b+b)%b;}
  function inverse(a,b){let u=1n,v=0n,c=b;while(c){const q=a/c;[a,c]=[c,a-q*c];[u,v]=[v,u-q*v];}assert(a===1n,"inverse");return mod(u,b);}
  function prime(p){if(p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true;}
  function seed(spec){const q=Number(spec.slice(1)),rot=spec[0]==="R",a=rot?q:2,b=q,points=[];for(let x=0;x<a;x++)for(let y=0;y<b;y++)points.push([rot?x-y:x,rot?x+y:y,(x+y)%2]);const mult=new Map(),norm=new Map(),proj=new Map();let max=0,coord=0;
    for(const p of points)for(const z of points){const x=p[0]-z[0],y=p[1]-z[1],t=x*x+y*y,k=x+","+y,ks=t+","+x;mult.set(k,(mult.get(k)||0)+1);norm.set(t,(norm.get(t)||0)+1);proj.set(ks,(proj.get(ks)||0)+1);max=Math.max(max,t);coord=Math.max(coord,Math.abs(x),Math.abs(y));}
    const hist={};for(const [k,r] of mult){const [x,y]=k.split(",").map(Number),t=x*x+y*y;let num=points.length*proj.get(t+","+x),den=r*norm.get(t);let g=Number(gcd(BigInt(num),BigInt(den)));const h=(num/g)+"/"+(den/g);hist[h]=(hist[h]||0)+r;}return {points,mult,norm,proj,max,coord,hist};}
  function control(n){let q=Math.ceil(Math.sqrt(2*n));while(Math.floor(q*q/2)<n)q++;let a=[],b=[];for(let x=0;x<q;x++)for(let y=0;y<q;y++)((x+y)%2?b:a).push([x,y]);a=a.slice(0,n);b=b.slice(0,n);let s=new Set();for(const p of a)for(const z of b){let x=p[0]-z[0],y=p[1]-z[1];s.add(x*x+y*y);}return s.size;}
  let out=[];
  for(const [name,specs,blocks,div] of cases){
    const seeds=specs.map(seed),primes=blocks.flat();assert(new Set(primes).size===primes.length,"distinct primes");
    blocks.forEach((bb,j)=>bb.forEach(p=>assert(prime(p)&&p%4===1&&p>seeds[j].max&&p>2*seeds[j].coord,"prime bound "+p)));
    const Q=blocks.map(bb=>bb.reduce((a,p)=>a*BigInt(p),1n)),P=Q.reduce((a,b)=>a*b,1n),w=Q.map(q=>P/q),inv=Q.map((q,j)=>inverse(w[j],q));
    let pts=[[0n,0n,0]];for(let j=0;j<seeds.length;j++){let next=[];for(const p of pts)for(const z of seeds[j].points)next.push([p[0]+w[j]*BigInt(z[0]),p[1]+w[j]*BigInt(z[1]),p[2]^z[2]]);pts=next;}
    const M=pts.length;assert(new Set(pts.map(p=>p[0]+","+p[1])).size===M,"point injectivity");
    let A=pts.filter(p=>p[2]===0),B=pts.filter(p=>p[2]===1);assert(A.length===B.length,"balance");
    const n=Math.floor(A.length/div);if(div!==1){const choose=(a,salt)=>a.map((p,i)=>[p,(Math.imul(i+1,2654435761)+salt)>>>0]).sort((x,y)=>x[1]-y[1]).slice(0,n).map(x=>x[0]);A=choose(A,10007);B=choose(B,101); }
    let counts=new Map(),labels=new Set(),maxPin=0,g=0n;
    for(const a of A){const h=new Map();for(const b of B){const x=a[0]-b[0],y=a[1]-b[1],L=x*x+y*y,k=x+","+y;assert(L>0n,"disjoint");counts.set(k,(counts.get(k)||0)+1);labels.add(L);h.set(L,(h.get(L)||0)+1);maxPin=Math.max(maxPin,h.get(L));}}
    for(const L of labels)g=gcd(g,L);
    let groups=new Map(),labSig=new Map(),checks=0,edgeCount=0;
    for(const [key,multiplicity] of counts){const [X,Y]=key.split(",").map(BigInt),L=X*X+Y*Y;let tt=[],ss=[],cap=1n,num=1n,den=1n,xr=0n,yr=0n;
      for(let j=0;j<Q.length;j++){let x=mod(X*inv[j],Q[j]),y=mod(Y*inv[j],Q[j]);if(2n*x>Q[j])x-=Q[j];if(2n*y>Q[j])y-=Q[j];const xx=Number(x),yy=Number(y),t=xx*xx+yy*yy,r=seeds[j].mult.get(xx+","+yy);assert(r!==undefined,"local difference");assert(mod(L-w[j]*w[j]*BigInt(t),Q[j])===0n,"norm residue");tt.push(t);ss.push(xx);cap*=BigInt(r);num*=BigInt(seeds[j].proj.get(t+","+xx));den*=BigInt(seeds[j].norm.get(t));xr+=w[j]*x;yr+=w[j]*y;checks++;}
      assert(xr===X&&yr===Y,"difference reconstruction");assert(BigInt(multiplicity)<=cap,"edge multiplicity");edgeCount+=multiplicity;const sig=tt.join(","),pr=ss.join(",");if(labSig.has(L))assert(labSig.get(L)===sig,"signature separation");else labSig.set(L,sig);
      if(!groups.has(sig))groups.set(sig,{proj:new Map(),num:0n,den,labels:new Set()});const h=groups.get(sig);assert(h.den===den,"conditional denominator");h.proj.set(pr,(h.proj.get(pr)||0)+1);h.num+=num;h.labels.add(L);
    }
    let lineBound=0,weightChecks=0;for(const h of groups.values()){const c=Math.max(...h.proj.values());assert(h.num<=BigInt(c)*h.den,"weighted line bound");assert(2*h.labels.size>=c,"circle bound");lineBound+=Math.ceil(c/2);weightChecks++;}
    assert(edgeCount===n*n&&labSig.size===labels.size&&labels.size>=lineBound,"full palette");
    let maxN=0n;for(const p of A.concat(B)){const N=p[0]*p[0]+p[1]*p[1];if(N>maxN)maxN=N;}
    let active=0;for(const p of primes){let yes=false,no=false;for(const L of labels){if(L%BigInt(p)===0n)yes=true;else no=true;if(yes&&no)break;}if(yes&&no)active++;}
    out.push({name,specs,blocks,div,M,n,edges:n*n,vectors:counts.size,palette:labels.size,signatures:groups.size,lineBound,checks,weightChecks,gcd:g.toString(),diameterSubperiod:4n*maxN<P*P,active,primeCount:primes.length,maxPin,grid:control(n)});
  }
  return {cases:out,local:{R2:seed("R2").hist,R3:seed("R3").hist,R4:seed("R4").hist},side3Product:3n**108n>2n**171n};
}
console.log(JSON.stringify(experiment(),null,2));
