// All calculations use integer powers and exact floor division.
function row(B, M, J) {
  const A = B+1n, a=B**2n, b=A**2n, G=4n*M+6n*A, E=9976n, D=10000n;
  const T=30n*b**(5n*(M+1n)), K0=J-M-A;
  if (K0<0n) throw Error("insufficient ranks");
  let weight=0n, orientedWeight=0n, signal=0n;
  for(let d=0n;d<=M;d++){
    const u=B**(2n*d), v=A**(2n*d), t1=u*u, w2=v*v;
    const alpha3=a*b**4n+a*a*b**3n+a**3n*b*b;
    const alpha5=alpha3+a**4n*b+a**5n;
    const N=30n*a*b**4n*w2*w2+5n*alpha3*t1*w2-3n*alpha5*t1*t1;
    const W=b**(5n*(M-d))*u*N;
    let num=1n, den=1n;
    const i=u*u+v*v, j=2n*v*v;
    for(let k=0;k<2;k++)[num,den]=[2n*j*num*den,j*den*den+i*num*num];
    const x=D*u*num/(v*den), y=D*num/den;
    if (x*x+y*y>2n*D*D) throw Error("disk");
    let h=0n;
    while(B**(12n*h)*(v**6n+u**6n)>A**(12n*(h+d)))h++;
    const Z=B**(6n*h)*u*(x*u+y*v)*A**(G-6n*h-4n*d);
    const cleared=2n*E**2n*(B**6n*A**G*W)**2n;
    if(cleared>(A**6n*T*Z)**2n)throw Error("monomial clearance");
    const orient=d===0n?1n:2n;
    weight+=W;orientedWeight+=orient*W;
    signal+=orient*(J-d-h)*Z;
  }
  if(2n*weight>orientedWeight+T)throw Error("diagonal correction");
  if(2n*E**2n*(B**6n*A**G*K0*orientedWeight)**2n>(A**6n*T*signal)**2n)
    throw Error("weighted signal");
  const k=(M+1n)/A,z=4n**k, den=30n*(b-a)*z;
  if(32n*z*a*b**(5n*(M+1n))>35n*a*b**(5n*(M+1n))+z*(b-a)*weight)
    throw Error("telescoped endpoint");
  const num=2n*a*(32n*z-35n)-den;
  if(num>0n){
    if(num*T>den*orientedWeight)throw Error("orientation endpoint");
    if(2n*E**2n*(B**6n*A**G*K0*num)**2n>(A**6n*den*signal)**2n)
      throw Error("full normalized signal");
  }
}
let exactRows=0,offsets=0;
for(let B=1n;B<=20n;B++)for(const M of [3n,8n,16n,32n,64n]){
  row(B,M,200n);
  exactRows++;offsets+=Number(M+1n);
}
const A=8192n,B=A-1n,J=2n**30n,M=10n*A,z=4n**10n,a=B*B,b=A*A;
const D=10000n,E=9976n,V=30n*(b-a)*z,F=2n*a*(32n*z-35n)-V;
const X=B**6n*(J-M-A),Y=A**6n;
const cost=D**2n*(8n*J*(A**4n-B**4n)+16n*A**4n)*(J*(A**12n-B**12n)+2n*A**12n);
const num=(A**4n-B**4n)**4n*2n*E**2n*(X*F)**2n,den=cost*(Y*V)**2n;
if(1506577056202085n*den>=1000000000000000n*num)throw Error("scalar separation");
console.log(JSON.stringify({exactRows,offsets,endpointNumerator:String(F),
  endpointDenominator:String(V),normalizedNumerator:String(num),normalizedDenominator:String(den),
  priceFloorQuintillionths:String(10n**18n*num/den)}));
