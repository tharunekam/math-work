/* Numerical check of exact algebraic identities; this does not test the
asymptotic Haar assertion. Coefficients include both degenerate and
genuinely skew examples. */
const frac=x=>x-Math.floor(x);
const circle=x=>Math.abs(x-Math.round(x));
const dot=(a,b)=>a.reduce((v,x,i)=>v+x*b[i],0);
const sum=a=>a.reduce((u,v)=>u+v,0);
function verifyPair(g,as,bs){
  const P=n=>g*n*n+sum(as.map((a,j)=>a*n*Math.floor(bs[j]*n)));
  const theta=n=>(2*g+dot(as,bs))*n+sum(as.map((a,j)=>bs[j]*frac(a*n)-a*frac(bs[j]*n)));
  let count=0,worst=0;
  for(let h=-5;h<=6;h++)for(let x=-12;x<=15;x++)for(let y=-14;y<=13;y++){
    const extra=z=>2*g*h*z+sum(as.map((a,j)=>a*h*Math.floor(bs[j]*z)+a*z*Math.floor(bs[j]*h)));
    const carries=sum(as.map((a,j)=>a*(x+y+h)*(Math.floor(bs[j]*(x+y+h))-Math.floor(bs[j]*x)-Math.floor(bs[j]*y)-Math.floor(bs[j]*h))));
    const reduced=P(x)+P(y)+P(h)+extra(x)+extra(y)+carries+x*theta(y)-sum(as.map((a,j)=>frac(a*y)*frac(bs[j]*x)));
    worst=Math.max(worst,circle(P(x+y+h)-reduced)); count++;
  }
  if(worst>2e-9)throw Error('cross-character expansion');
  return {count,worst};
}
function exceptional(basis,Ar,Br,g,D) {
  const lim=basis.length;
  const av=Ar.map(a=>dot(a,basis)),bv=Br.map(b=>dot(b,basis));
  const C=Array.from({length:lim},(_,i)=>Array.from({length:lim},(_,j)=>sum(Ar.map((a,k)=>D*D*a[i]*Br[k][j]))));
  const S=C.map((row,i)=>row.map((v,j)=>(v+C[j][i])/2));
  const K=C.map((row,i)=>row.map((v,j)=>(v-C[j][i])/2));
  for(let i=1;i<lim;i++)for(let j=1;j<lim;j++)if(K[i][j])throw Error('not exceptional');
  const q=g+dot(av,bv)/2-sum(basis.slice(1).map((v,j)=>K[0][j+1]*v/D**2));
  const looksRational=Array.from({length:100},(_,i)=>i+1).some(k=>circle(k*q)<1e-9);
  if(!looksRational)throw Error('nonrational remainder');
  const form=(x,M,y)=>sum(x.map((v,i)=>v*dot(M[i],y)));
  let count=0,worst=0;
  for(let n=-90;n<=90;n++){
    const T=basis.map(x=>x*n/D),l=T.map(Math.floor),z=T.map(frac);
    const floors=sum(Ar.map((a,j)=>D*dot(a,z)*Math.floor(D*dot(Br[j],z)+1e-10)));
    const residualSkew=sum(basis.slice(1).map((v,j)=>K[0][j+1]*(z[0]*v*n/D+l[j+1]*n/D)));
    const got=q*n*n+floors-(form(l,S,l)+form(z,S,z))/2+residualSkew;
    const want=g*n*n+sum(av.map((v,j)=>v*n*Math.floor(bv[j]*n+1e-10)));
    worst=Math.max(worst,circle(got-want));count++;
  }
  if(worst>2e-8)throw Error('exceptional horizontal reduction');
  return {count,worst};
}
const r=Math.sqrt(2),t=Math.sqrt(3);
const pairs=[verifyPair(0,[r],[t]),verifyPair(0,[r],[r]),verifyPair(-r,[r],[2*r+1]),verifyPair(-r*t,[r,t],[t,r]),verifyPair(1/3,[1/3,r,2*t],[t,r+2,1/4])];
const exceptions=[exceptional([1,r],[[0,1]],[[0,1]],0,1),exceptional([1,r],[[0,1]],[[1,2]],-r,1),exceptional([1,r,t],[[0,1,0],[0,0,1]],[[0,0,1],[0,1,0]],-r*t,1),exceptional([1,t],[[1/3,0]],[[0,1]],0,3)];
console.log(JSON.stringify({pairs,exceptions},null,2));
