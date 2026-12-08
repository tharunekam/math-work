// Directed integer arithmetic only. Run with node verify.js.
function verify() {
 const S=10n**24n, G=10000n,N=40000n,D=10000n;
 const ceil=(n,d)=>(n+d-1n)/d, must=(b,m)=>{if(!b)throw Error(m)};
 // log(x) for rational 1<=x<=3. atanh expansion, 30 positive terms.
 function logBounds(n,d){
  must(n>=d&&n<=3n*d,"log domain");
  let zl=(n-d)*S/(n+d),zu=ceil((n-d)*S,n+d);
  let l=zl,u=zu,lo=0n,hi=0n;
  const z2l=zl*zl/S,z2u=ceil(zu*zu,S);
  for(let k=0n;k<30n;k++){lo+=l/(2n*k+1n);hi+=ceil(u,2n*k+1n);l=l*z2l/S;u=ceil(u*z2u,S)}
  // z<=1/2, omitted tail 2*z^61/(61*(1-z^2)) < 10^-18.
  return [2n*lo,2n*hi+1000000n];
 }
 // Fbar(s) = [1+int_3^s log(t-2)/(t-1)dt]/s, 3<=s<=5.
 // Integrand is increasing, so left/right endpoint rectangles bound it.
 let Fl=[S/3n], Fu=[ceil(S,3n)], il=0n,iu=0n;
 function gb(k){let [l,u]=logBounds(G+k,G);return [l*G/(2n*G+k),ceil(u*G,2n*G+k)]}
 let prev=gb(0n);
 for(let k=1n;k<=2n*G;k++){
  let next=gb(k);
  il+=prev[0]/G;iu+=ceil(next[1],G);
  Fl.push((S+il)*G/(3n*G+k));
  Fu.push(ceil((S+iu)*G,3n*G+k));
  prev=next;
 }
 function fLower(A,a){
  // fbar(s) for 4<s<6: (log 3 + int_3^(s-1) Fbar(v)dv)/s.
  must(A>4n*a&&A<6n*a,"f domain");
  let len=(A-4n*a)*G, q=len/a, rem=len%a;
  let total=logBounds(3n,1n)[0];
  for(let k=1n;k<=q;k++)total+=Fl[Number(k)]/G;
  if(rem)total+=Fl[Number(q+1n)]*rem/(a*G);
  return total*a/A;
 }
 function FUpper(num,den){
  must(num>0n&&num<=5n*den,"F domain");
  if(num<=3n*den)return ceil(S*den,num);
  // Fbar is nonincreasing; the left mesh endpoint bounds above.
  return Fu[Number((num-3n*den)*G/den)];
 }
 const rows=[];
 for(const row of [{A:7075,a:1380,b:6975,EH:7080},{A:7100,a:1500,b:6990,EH:7110}]){
  let {A,a,b,EH}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,BigInt(v)]));
  must(A+1n<EH&&a<b&&b<A,"modulus reserve");
  let f=fLower(A,a),I=0n;
  for(let k=0n;k<N;k++){
   let l=a*N+(b-a)*k,rr=l+b-a;
   let F=FUpper(A*N-rr,a*N);
   // (b-a)/(D*N) * (D*N/l - D/b) * F
   I+=ceil((b-a)*(b*N-l)*F,N*l*b);
  }
  let eta=S/4000n;
  let T=ceil(20001n*S,b)-S+ceil((I+eta)*S,f-eta);
  must(T<3n*S,"strict P3 threshold");
  rows.push({...row,scale:S.toString(),f_lower:f.toString(),I_upper:I.toString(),T_upper:T.toString(),outer_cells:Number(N)});
 }
 return {status:"PASS",mesh_denominator:Number(G),rows};
}
console.log(JSON.stringify(verify(),null,2));
