function independentCertifiedSaturation(tests){
 const N=912056515272n,Ms=[342n,5208n,618n,11742n,12696n,15000n];
 function square(n){let s=0n,bit=1n;while(bit*bit<=n)bit*=2n;for(;bit;bit/=2n){if((s+bit)**2n<=n)s+=bit;}if(s*s!==n)throw Error("wrong discriminant");return s;}
 const points=Ms.map(m=>[12n*N*m,12n*N*square(3n*m*(4n*N-m**3n))*m,m]);
 function det(A){if(A.length===1)return A[0][0];return A[0].reduce((v,x,j)=>v+(j%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);}
 function prime(n){if(n<=1)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;}
 const primes=Array.from({length:109},(_,i)=>i+5).filter(prime);
 if(primes.join()!==tests.map(r=>r.ell).join())throw Error("missing index prime");
 let fields=0,equalities=0;const determinants=[];
 for(const {ell,evidence} of tests){if(evidence.length!==6)throw Error("incomplete matrix");const l=BigInt(ell);
  for(const {p,generator,row} of evidence){if(!prime(p)||p%3!==2||(p+1)%ell||N%BigInt(p)===0n||p<=3)throw Error("bad test field");
   const P=BigInt(p),m=x=>(x%P+P)%P,normalize=A=>A.map(m),O=[1n,1n,0n],B=m(-432n*N**2n);
   function dbl(A){const [x,y,z]=A;if(!z||!y)return O;const s=4n*x*y*y,t=3n*x*x,X=m(t*t-2n*s);return normalize([X,t*(s-X)-8n*y**4n,2n*y*z]);}
   function add(A,C){let [x,y,z]=A,[u,v,w]=C;if(!z)return C;if(!w)return A;
    const x1=m(x*w*w),x2=m(u*z*z),y1=m(y*w**3n),y2=m(v*z**3n);
    const H=m(x2-x1),r=m(y2-y1);if(!H)return r?O:dbl(A);
    const e=m(H**3n),s=m(x1*H*H),X=m(r*r-e-2n*s);return normalize([X,r*(s-X)-y1*e,H*z*w]);}
   function times(A,n){if(!n)return O;let k=BigInt(n),R=O,T=A;for(;k;k/=2n){if(k%2n)R=add(R,T);T=dbl(T);}return R;}
   function eq(A,C){if(!A[2]||!C[2])return !A[2]&&!C[2];return !m(A[0]*C[2]**2n-C[0]*A[2]**2n)&&!m(A[1]*C[2]**3n-C[1]*A[2]**3n);}
   const T=[BigInt(generator[0]),BigInt(generator[1]),1n];if(m(T[1]**2n-T[0]**3n-B)||!eq(times(T,l),O))throw Error("bad modular generator");
   for(let i=0;i<6;i++){const Q=normalize(points[i]);if(m(Q[1]**2n-Q[0]**3n-B*Q[2]**6n))throw Error("bad input");
    if(!eq(times(Q,(p+1)/ell),times(T,row[i])))throw Error("bad modular linear form");equalities++;}
   fields++;
  }const d=det(evidence.map(e=>e.row.map(BigInt)));if(d%l===0n)throw Error("singular matrix");
  determinants.push({ell,determinant:String(d),residue:Number((d%l+l)%l)});
 }return {primes:primes.length,fields,modular_equalities:equalities,determinants};
}
const inputs=require("./certificate.json");
console.log(JSON.stringify(independentCertifiedSaturation(inputs.tests),null,2));
