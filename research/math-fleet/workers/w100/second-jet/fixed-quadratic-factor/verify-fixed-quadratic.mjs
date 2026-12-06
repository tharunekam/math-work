// Fixed quadratic q and the two minor certificates for each projected dimension.
function quadraticMask(r,k,lambda,b) {
 const n=r+k,I=Array.from({length:n},(_,i)=>i),A=I.map((_,i)=>i<r?lambda[i]:0), C=(b,i,j,l)=>(i===j?A[i]*b[l]:0)+(i===l?A[i]*b[j]:0)+(j===l?A[j]*b[i]:0);
 // rows by output coordinate and symmetric degree-four monomial, columns (output,input) of M.
 const rows=new Map();for(const i of I)for(const x of I)for(const y of I)for(const z of I)for(const w of I){
 const key=i+':'+[x,y,z,w].sort().join(),R=rows.get(key)||Array(n*n).fill(0);for(const h of I)for(const a of I){
 const base=I.map(i=>+(i===a));
 R[a*n+y]+=2*C(b,i,x,h)*C(base,h,z,w);
 R[a*n+h]+=5*C(base,i,x,y)*C(b,h,z,w);
 R[a*n+x]-=4*C(base,i,y,h)*C(b,h,z,w);
 }rows.set(key,R)}
 return [...rows.values()];
}
function determinant(Matrix){const a=Matrix.map(r=>r.map(BigInt)),n=a.length;let prev=1n,sign=1n;for(let k=0;k<n-1;k++){const i=a.findIndex((r,h)=>h>=k&&r[k]!==0n);if(i<0)return 0n;if(i!==k){[a[k],a[i]]=[a[i],a[k]];sign=-sign}const v=a[k][k];for(let t=k+1;t<n;t++)for(let j=k+1;j<n;j++){const h=v*a[t][j]-a[t][k]*a[k][j];if(h%prev!==0n)throw Error('Bareiss');a[t][j]=h/prev;}prev=v;}return sign*a[n-1][n-1];}
function minorPolynomial(a,b,rows,det){const n=rows.length,fac=[1n];for(let k=1;k<=n;k++)fac.push(fac[k-1]*BigInt(k));const vals=Array.from({length:n+1},(_,t)=>det(rows.map(i=>a[i].map((v,j)=>v+t*b[i][j]))));let diffs=vals,basis=[1n],p=Array(n+1).fill(0n);for(let k=0;k<=n;k++){const weight=diffs[0]*fac[n]/fac[k];for(let i=0;i<basis.length;i++)p[i]+=weight*basis[i];const w=Array(basis.length+1).fill(0n);for(let i=0;i<basis.length;i++){w[i+1]+=basis[i];w[i]-=BigInt(k)*basis[i]}basis=w;diffs=diffs.slice(1).map((v,i)=>v-diffs[i])}return p.map(x=>{if(x%fac[n])throw Error('interpolation');return x/fac[n]})}
function polyGcd(a,b){function gcd(x,y){x=x<0n?-x:x;y=y<0n?-y:y;while(y){[x,y]=[y,x%y]}return x}
function primitive(p){p=p.slice();while(p.length&&p.at(-1)===0n)p.pop();if(!p.length)return [];const g=p.reduce(gcd,0n)*(p.at(-1)<0n?-1n:1n);return p.map(x=>x/g)}a=primitive(a);b=primitive(b);while(b.length){while(a.length>=b.length){const shift=a.length-b.length,lead=a.at(-1),v=b.at(-1);a=primitive(a.map((x,j)=>x*v-(j>=shift?b[j-shift]:0n)*lead))}[a,b]=[b,a]}return a}
const cases=[{"r":1,"k":1,"picks":[[1,0,2,3],[5,2,6,3]]},{"r":1,"k":2,"picks":[[1,0,4,3,6,2,17,7,8],[15,3,4,0,6,19,31,7,34]]},{"r":2,"k":1,"picks":[[2,4,0,11,7,6,5,8,9],[21,18,12,15,3,6,0,31,40]]},{"r":2,"k":2,"picks":[[2,5,0,8,21,11,10,14,7,13,16,12,24,43,17,18],[4,21,48,82,55,70,75,43,36,58,2,94,116,14,128,63]]}];
function certify(datum) {
  const {r,k,picks}=datum,n=r+k,unit=i=>Array.from({length:n},(_,j)=>+(i===j));
  const A=Array(r).fill(1),a=quadraticMask(r,k,A,unit(r)),b=quadraticMask(r,k,A,unit(0));
  const polynomials=picks.map(rows=>minorPolynomial(a,b,rows,determinant));
  const g=polyGcd(...polynomials);
  if(g.length!==1||g[0]!==1n)throw Error('nonconstant minor gcd');
  return {active:r,radical:k,columns:n*n,rows:picks,
          determinant_polynomials:polynomials.map(P=>P.map(String)),primitive_gcd:g.map(String)};
}
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),mv=(A,v)=>A.map(row=>dot(row,v));
const add=(a,b,r=1)=>a.map((x,i)=>x+r*b[i]),scale=(a,r)=>a.map(x=>r*x);
const diag=(A,x)=>A.map((v,i)=>v*x[i]),tr=A=>A[0].map((_,j)=>A.map(row=>row[j]));
function tensor(A,b,x,y) {
  return add(add(scale(b,dot(diag(A,x),y)),diag(A,y),dot(b,x)),diag(A,x),dot(b,y));
}
function controls(n,seed) {
  const I=Array.from({length:n},(_,i)=>i),f=(i,j)=>(13*i+7*j*j+11*seed*i+5*seed)%17-8;
  const A=I.map(i=>(i+2)%4-1), b=I.map(i=>f(i,2)),v=I.map(i=>f(i+2,1)),M=I.map(i=>I.map(j=>f(i,j)));
  function qvector(A,b,M,v) {
    const c=(x,y)=>tensor(A,b,x,y), J=(w,x,y)=>tensor(A,mv(M,w),x,y),F=c(v,v);
    return add(add(scale(c(v,J(v,v,v)),2),J(F,v,v),5),J(v,v,F),-4);
  }
  function test(a,b) {
    const x=Array.isArray(a)?a:[a], y=Array.isArray(b)?b:[b];
    if(x.length!==y.length||x.some((u,i)=>!Number.isSafeInteger(u)||u!==y[i]))throw Error('coefficient');
  }
  const Av=diag(A,v),q=dot(v,Av),R=dot(Av,Av),t=dot(b,v),s=dot(v,mv(M,v));
  const scalar=q*q*(15*dot(mv(M,b),v)-2*dot(mv(M,v),b))
       +30*q*t*dot(mv(M,Av),v)-4*q*s*dot(b,Av)-4*q*t*dot(Av,mv(M,v))-8*s*t*R;
  test(dot(v,qvector(A,b,M,v)),scalar);
  const K=M.map((row,i)=>row.map((u,j)=>u-M[j][i])),mu=seed%4-1;
  const conformal=K.map((row,i)=>row.map((x,j)=>x+(i===j?mu*A[i]:0)));
  const reduced=q*dot(add(scale(diag(A,b),9*mu),mv(K,b),17),v)
                 +t*(18*mu*R-34*dot(Av,mv(K,v)));
  test(dot(v,qvector(A,b,conformal,v)),q*reduced);
  const A2=I.map(i=>i<2?2:i<4?1:0),b2=I.map(i=>i===3?3:0);
  const K2=K.map((row,i)=>row.map((x,j)=>A2[i]===A2[j]&&i!==3&&j!==3?x:0));
  const Av2=diag(A2,v),q2=dot(Av2,v),R2=dot(Av2,Av2),t2=dot(b2,v),Kv=mv(K2,v);
  test(qvector(A2,b2,K2,v),scale(add(scale(diag(A2,Kv),3*q2*t2),Kv,-q2*dot(b2,Av2)-2*t2*R2),4));
  return 3;
}
let count=0;for(let n=2;n<=7;n++)for(let s=0;s<20;s++)count+=controls(n,s);
console.log(JSON.stringify({ordinary_quartic_controls:count,projection_cases:cases.map(certify)},null,2));
