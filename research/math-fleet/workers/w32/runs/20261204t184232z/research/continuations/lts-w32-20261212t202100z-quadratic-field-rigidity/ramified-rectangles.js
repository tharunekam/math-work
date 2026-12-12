function experiment(){
 const cases=[
  {P:5,Q:13,extras:[],M:18,H:2},
  {P:13,Q:29,extras:[],M:36,H:3},
  {P:13,Q:101,extras:[],M:108,H:4},
  {P:17,Q:109,extras:[5],M:125,H:3},
  {P:29,Q:101,extras:[5,13],M:160,H:4},
  {P:13,Q:101,extras:[5,17],M:256,H:3},
  {P:29,Q:137,extras:[5,13,17],M:256,H:4},
  {P:13,Q:29,extras:[5],M:150,H:3},
  {P:5,Q:13,extras:[17],M:120,H:4},
  {P:13,Q:17,extras:[5],M:110,H:4}
 ];
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return Math.abs(a)}
 function tau(n){let t=0;for(let a=1;a*a<=n;a++)if(n%a===0)t+=a*a===n?1:2;return t}
 function points(M,H,h,k,n=M*H){let out=[];for(let y=0;y<H;y++)for(let x=0;x<M;x++)if(out.length<n)out.push([2*x+h,2*y+k]);return out}
 function complete(A,B,d){const s=new Set();let g=0;for(const [x,y] of A)for(const [u,v] of B){let z=(x-u)**2+d*(y-v)**2;if(!Number.isSafeInteger(z)||z<=0)throw Error("nonpositive or unsafe");s.add(z)}for(const z of s)g=gcd(g,z);return {K:s.size,gcd:g}}
 let rows=[];
 for(const c of cases){
  let {P,Q,extras,M,H}=c,d0=extras.reduce((a,b)=>a*b,1),d=P*Q*d0,n=M*H;
  let A=points(M,H,0,0),B=points(M,H,1,1),ctl=points(M,H,1,0);
  let a=complete(A,B,d),b=complete(A,ctl,d);
  let m=Math.ceil(Math.sqrt(n)),h=Math.ceil(n/m),square=complete(points(m,h,0,0,n),points(m,h,1,1,n),1);
  let F=new Map();for(let j=1;j<=H;j++)for(let i=1;i<=M;i++){let z=(2*i-1)**2+d*(2*j-1)**2;if(!F.has(z))F.set(z,[]);F.get(z).push([i,j])}
  if(F.size!==a.K)throw Error("difference alphabet mismatch");
  let pairCount=0,maxFiber=0;for(const f of F.values()){pairCount+=f.length*(f.length-1)/2;maxFiber=Math.max(maxFiber,f.length)}
  let exactPairs=0,divisorCap=0;
  for(let j=1;j<=H;j++)for(let k=j+1;k<=H;k++){
    let N=d*(k-j)*(k+j-1);divisorCap+=tau(N);
    for(let u=1;u*u<N;u++)if(N%u===0){let v=N/u;if((u+v)%2===1&&u+v<=2*M-1)exactPairs++}
  }
  if(exactPairs!==pairCount||a.K<n-divisorCap)throw Error("factorization mismatch");
  let designated=0;
  for(let j=1;j<H;j++)for(let e=1;e<=d0;e++)if(d0%e===0){let u=P*e,v=2*Q*j*(d0/e);let x=u+v,xp=Math.abs(u-v);if(x<=2*M-1){let z=x*x+d*(2*j-1)**2,zp=xp*xp+d*(2*j+1)**2;if(xp===0||z!==zp||!F.has(z))throw Error("witness");designated++}}
  if(a.K>n-designated)throw Error("forest bound");
  const R2=(2*M-1)**2+d*(2*H-1)**2;
  rows.push({...c,d,d0,n,edgesEach:n*n,halfShift:a,axialControl:b,squareControl:square,signOnly:n,collisionPairs:pairCount,divisorCap,maxFiber,designated,R2,normalizedRadiusBelowD:R2<2*d*d});
 }
 return {kind:"research only; integer values of x^2+d*y^2; d squarefree Gaussian-split primes, ramified in this different form; no Gaussian CRT assertion",rows,completeEdges:rows.reduce((s,r)=>s+3*r.edgesEach,0)};
}
console.log(JSON.stringify(experiment(),null,2));
