const fs=require('fs');
const input=JSON.parse(fs.readFileSync(__dirname+'/../lts-w32-20261210t195352z/subperiod-coupling.json','utf8'));
const cases=JSON.parse(fs.readFileSync(__dirname+'/moving-masks.json','utf8'));
function replay(input,cases) {
 let total=0,normalizedTotal=0,coefficientChecks=0,angleChecks=0,rows=[];
 const N=([x,y])=>x*x+y*y, abs=x=>x<0n?-x:x, gcd=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x}, mod=(x,m)=>(x%m+m)%m, check=(v,m)=>{if(!v)throw Error(m)}, max=(x,y)=>x>y?x:y;
 for(const c of cases){
  const seed=input.seeds[c.seedIndex],m=c.m,s=c.s,Q=BigInt(c.Q),q=BigInt(c.q),t=BigInt(c.t),T0=BigInt(seed.T0),T=T0*t,W=Q*q;
  const U=[];
  for(let h=0;h<m;h++){
   let x=1n,y=0n;
   for(let j=0;j<seed.factors.length;j++){const a=BigInt(seed.factors[j][0]),b=BigInt(seed.factors[j][1])*((h>>j)&1?1n:-1n);[x,y]=[a*x-b*y,b*x+a*y]}
   U.push([x,y]);check(N(U[h])===Q,"norm");
  }
  const A=[],B=[],AX=[],BY=[],ks=c.ks.map(BigInt);let M=0n;
  for(let h=0;h<m;h++){
   const [xx,yy]=seed.xy[h].map(BigInt),u=xx+yy,d=xx-yy,[a,b]=U[h];
   const X=ks.map(k=>k*(t*u+d)/2n),Y=ks.slice(0,s).map(k=>k*(t*u-d)/2n);
   for(let i=0;i<X.length;i++){let x=X[i];M=max(M,abs(x));A.push([q*(a*x-b*q),q*(b*x+a*q)]);AX.push({h,x,slope:ks[i]*u/2n})}
   for(let i=0;i<Y.length;i++){let y=Y[i];M=max(M,abs(y));for(let sign of [1n,-1n]){B.push([a*(q-2n)*y-b*(q*q+sign*2n*T*y),b*(q-2n)*y+a*(q*q+sign*2n*T*y)]);BY.push({h,y,slope:ks[i]*u/2n,sign})}}
  }
  let [a,b]=U[0];[a,b]=[a*a-b*b,2n*a*b];let z=[a*(1n-T*T)+2n*b*T,b*(1n-T*T)-2n*a*T];A.push(z);B.push([-z[0],z[1]]);
  check(new Set([...A,...B].map(z=>z.join(","))).size===2*c.n,"replay disjoint");
  const G=BigInt(c.primitive);check([1n,2n,4n].includes(G),"normalization scope");
  let ox=0n,oy=0n;
  if(G===2n)ox=mod(z[0]+z[1],2n);
  if(G===4n){ox=mod(z[0],2n);oy=mod(z[1],2n)}
  const normalize=([x,y])=>{x-=ox;y-=oy;if(G===2n){check((x+y)%2n===0n&&(y-x)%2n===0n,"integral divide");return [(x+y)/2n,(y-x)/2n]}if(G===4n){check(x%2n===0n&&y%2n===0n,"integral half");return [x/2n,y/2n]}return [x,y]};
  const AA=A.map(normalize),BB=B.map(normalize);
  let R=0n;for(const z of [...AA,...BB])R=max(R,N(z));
  const labels=new Set(),newLabels=new Set(),bins=new Map(),angleWitness=new Map();let gg=0n,ng=0n;
  const error=8n*Q*q**3n*M+4n*Q*q*q*M*M;
  check(q>10n*Q*M&&error<q**4n,"angular separation condition");
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
   const [a,b]=A[i],[c0,d]=B[j],L=N([a-c0,b-d]);labels.add(L);gg=gcd(gg,L);total++;
   const l=N(AA[i])+N(BB[j])-2n*(AA[i][0]*BB[j][0]+AA[i][1]*BB[j][1]);newLabels.add(l);ng=gcd(ng,l);normalizedTotal++;
   check(G*l===L&&l>0n,"normalization label transport");
   if(i<AX.length&&j<BY.length){
    const h=AX[i].h,g=BY[j].h,[a,b]=U[h],[c,d]=U[g],r=a*c+b*d,I=b*c-a*d,center=2n*(Q-r)*q**4n;
    check(abs(L-center)<=error,"angular error bound");angleChecks++;
    if(bins.has(L))check(bins.get(L)===r,"angular bin collision");else bins.set(L,r);
    if(h!==g&&!angleWitness.has(r))angleWitness.set(r,[h,g]);
    check(l%W===0n&&gcd(l/W,W)===1n,"normalized exact odd core divisor");
   }
  }
  let chosen=new Set();
  for(const [r,[h,g]] of angleWitness)for(let k=0;k<s;k++){
   const i=h*2*s,j=g*2*s+2*k,[a,b]=U[h],[c,d]=U[g],p=AX[i].slope,v=BY[j].slope;
   // Vector coefficients of t^4 and t^3, independent of the full polynomial formula.
   const v4=[-(b-d)*T0**4n,(a-c)*T0**4n],v3=[(a*p-c*v)*T0*T0,(b*p-d*v)*T0*T0];
   check(N(v4)===2n*(Q-r)*T0**8n&&2n*(v4[0]*v3[0]+v4[1]*v3[1])===2n*T0**6n*(b*c-a*d)*(v-p),"leading coefficients");coefficientChecks++;
   chosen.add(N([AA[i][0]-BB[j][0],AA[i][1]-BB[j][1]]));
  }
  check(labels.size===c.K&&newLabels.size===c.K&&gg===G&&ng===1n&&R<W**4n,"full primitive replay");
  check(chosen.size===c.chosenActualLabels&&chosen.size>=angleWitness.size*Math.ceil(s/2),"angular witness");
  rows.push({seedIndex:c.seedIndex,variant:c.variant,n:c.n,K:newLabels.size,originalG:String(G),normalizedG:String(ng),normalizedRadiusSquared:String(R),subperiod:true,angleClasses:angleWitness.size,chosenActual:chosen.size,guaranteed:angleWitness.size*Math.ceil(s/2),qOver10QM_integerFloor:String(q/(10n*Q*M)),errorNumerator:String(error),errorDenominator:String(q**4n)})
 }
 return {total,normalizedTotal,coefficientChecks,angleChecks,rows};
}
console.log(JSON.stringify(replay(input,cases),null,2));
