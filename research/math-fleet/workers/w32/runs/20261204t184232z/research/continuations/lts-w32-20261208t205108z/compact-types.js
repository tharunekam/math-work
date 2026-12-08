// Research only. Exact Gaussian arithmetic; finite actual complete palettes.
function experiment(){
const P=[[5,13,17,29,37],[1009,1013,1021,1033,1049]],ps=P.flat(),q=ps.reduce((a,b)=>a*BigInt(b),1n);
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([x,y])=>x*x+y*y,abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a}
function sqrt(x){if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){const b=(a+x/a)/2n;if(b>=a)return a;a=b}}
function round(a,b){return a>=0n?(2n*a+b)/(2n*b):-((2n*(-a)+b)/(2n*b))}
function split(p){for(let i=1;i*i<p;i++)for(let j=i;j*j+i*i<=p;j++)if(i*i+j*j===p)return [BigInt(i),BigInt(j)];throw Error('not split')}
const primes=ps.map(BigInt),factors=ps.map(split),S=sqrt(q*BigInt(P[0].at(-1)*P[1].at(-1))),h=[7n*S,5n*S],h2=[6n*S,5n*S];
const D=([x,y],[u,v])=>(x-u)**2n+(y-v)**2n, key=([x,y])=>x+','+y;
function pool(center){
 const out=[];
 for(const f of P[0])for(const g of P[1]){
  const Z=BigInt(f*g),remaining=ps.filter(p=>p!==f&&p!==g),candidates=new Map();
  for(let mask=0;mask<2**remaining.length;mask++){
   let a=[Z,0n];for(let j=0;j<remaining.length;j++){let r=factors[ps.indexOf(remaining[j])];if(mask&(1<<j))r=[r[0],-r[1]];a=mul(a,r)}
   const den=q*Z;if(norm(a)!==den)throw Error('ideal norm');
   const m=mul(center,[a[0],-a[1]]).map(x=>round(x,den));
   for(let dx=-1;dx<=1;dx++)for(let dy=-1;dy<=1;dy++){
    const p=mul(a,[m[0]+BigInt(dx),m[1]+BigInt(dy)]);
    if(p[1]<=0n||gcd(gcd(...p),q)!==Z)continue;
    if(norm(p)%q)throw Error('norm');
    candidates.set(key(p),p);
   }
  }
  const list=[...candidates.values()];list.sort((a,b)=>{const x=D(a,center),y=D(b,center);return x<y?-1:x>y?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:a[1]>b[1]?1:0});
  out.push(list);
 }return out;
}
const pools=[pool(h),pool(h2)],reflect=([x,y])=>[x,-y];
function diameter2(a){let d=0n;for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){const t=D(a[i],a[j]);if(t>d)d=t}return d}
function analyze(A,B){
 const n=A.length,counts=new Map(),Ds=[diameter2(A),diameter2(B)],z=[A,B].map(C=>C.map(p=>gcd(gcd(...p),q)));let GCD=0n,edge=0,blockChecks=0;
 for(const a of A)for(const b of B){const d=D(a,b);if(d<=0n)throw Error('overlap');const d2=norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]);if(d!==d2)throw Error('distance');GCD=gcd(GCD,d);counts.set(d,(counts.get(d)||0)+1);edge++;for(const Pj of P){if(!Pj.some(p=>d%BigInt(p)===0n))throw Error('block');blockChecks++}}
 let E=0,groups=0,nontriv=0,minPin=n,maxFiber=0,largeShared=0,radGcd=0,sameRadius=0,fullPairChecks=0;const maxU=[...A,...B].reduce((m,p)=>norm(p)/q>m?norm(p)/q:m,0n);
 for(let c=0;c<2;c++){
  const C=c?B:A,Opp=c?A:B,diam=Ds[1-c];
  for(let i=0;i<n;i++){
   const a=C[i],Z=z[c][i],rows=new Map(),gs=new Map();
   for(let j=0;j<n;j++){const dist=D(a,Opp[j]);if(!rows.has(dist))rows.set(dist,[]);rows.get(dist).push(j)}
   minPin=Math.min(minPin,rows.size);
   for(const row of rows.values()){
    maxFiber=Math.max(maxFiber,row.length);
    for(const j of row)for(const l of row){if(j===l)continue;E++;const b=Opp[j],cc=Opp[l],dx=b[0]-cc[0],dy=b[1]-cc[1],g=gcd(dx,dy),v=[dx/g,dy/g],M=norm(v),h=a[0]*v[0]+a[1]*v[1];
     let F=1n,G=1n,Et=1n,cnt=1n;for(const p of primes){if(h%p!==0n){G*=p;cnt*=2n}else if(M%p!==0n)F*=p;else Et*=p}
     if(q!==Et*F*G||Z%F||g%G||M%Et||g*g*M>diam)throw Error('partition');
     if(G>1n)nontriv++;
     const d0=gcd(z[1-c][j],z[1-c][l]);if(d0>1n)largeShared++;
     const ub=norm(b)/q,uc=norm(cc)/q;if(ub===uc)sameRadius++;if(gcd(ub,uc)>=500n)radGcd++;
     let divs=[1n];for(const p of primes)if(d0%p===0n)divs.push(...divs.map(d=>d*p));
     for(const d of divs){if(g%d||gcd(d,G)!==1n)throw Error('shared factor');fullPairChecks++;
      const k=[v[0],v[1],g,d].join(',');if(!gs.has(k))gs.set(k,{num:0n,cnt,d,G,M});gs.get(k).num++;
     }
    }
   }
   for(const {num,cnt,d,G,M} of gs.values()){
    groups++;
    if(num>cnt&&(num-cnt)**2n*d*d*G*G*M>cnt*cnt*diam)throw Error('localized capacity');
   }
  }
 }
 return {n,K:counts.size,edge,blockChecks,spectrum_gcd:String(GCD),ordered:E,groups,nontriv,fullPairChecks,largeShared,radGcdGe500:radGcd,sameRadius,minPin,maxFiber,diameterSquared:Ds.map(String),X:Ds.map(t=>Number(t)/Number(q)),maxU:String(maxU),types:z.map(t=>new Set(t.map(String)).size)};
}
let results=[];
for(const quota of [4,8,16]){
 const A=pools[0].flatMap(p=>p.slice(0,quota));
 for(const mode of ["paired-reflection","separate-centers","co-located-alternating"]){
  const B=mode==="co-located-alternating"?pools[0].flatMap(p=>p.slice(0,2*quota).filter((_,i)=>i%2===1)):(mode==="paired-reflection"?A:pools[1].flatMap(p=>p.slice(0,quota))).map(reflect);
  const C=mode==="co-located-alternating"?pools[0].flatMap(p=>p.slice(0,2*quota).filter((_,i)=>i%2===0)):A;
  if(new Set(A.map(key)).size!==A.length||new Set(B.map(key)).size!==B.length||A.length!==25*quota||B.length!==A.length)throw Error('quota');
  results.push({mode,...analyze(C,B)});
 }
}
return {primes:P,q:String(q),center:h.map(String),center2:h2.map(String),candidateMin:pools.map(x=>Math.min(...x.map(p=>p.length))),results};
}
if(typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(experiment(),null,2));
