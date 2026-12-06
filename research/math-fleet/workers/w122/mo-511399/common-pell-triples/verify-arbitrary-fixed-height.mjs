function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }
function fixedHeightFamily(h,m){
 h=BigInt(h);m=BigInt(m);if(h<1n||h%2n===0n||m<0n)throw Error('parameter');
 const z=2n*h*h+1n+4n*h**4n*m;
 const a=h+2n*h*m*(2n*h*h+1n)+4n*h**5n*m*m,b=4n*h*(a*h+1n),N=2n*a*h+1n;
 const start=(h-1n)/2n+h**3n*m;
 if(gcd(a,b)!==h||N*N!==a*b+1n||1n+b*h!==z*z||4n*h*start*start+(4n*h+2n)*start+1n!==a*h*h)throw Error('family');
 return {h,m,z,a,b,N,start};
}
function concrete(row,index){
 const {h,a,b,N}=row,j=BigInt(index),d=a*b;
 let k=j<0n?-j:j,T=1n,S=0n,X=N,Y=1n;
 while(k){if(k%2n)[T,S]=[T*X+d*S*Y,T*Y+S*X];k/=2n;if(k)[X,Y]=[X*X+d*Y*Y,2n*X*Y]}
 if(j<0n)S=-S;
 const P=T+a*S,Q=T+b*S;
 const u=(P*P-1n)/a,v=((N*P+a*Q)**2n-1n)/a,w=N*u+P*Q;
 const C=a+b+2n*(N+1n)*w;
 if(w*w!==1n+u*v||w%a||gcd(gcd(a,b),C)!==h)throw Error('ladder');
 const abc=[a/h,b/h,C/h],marks=[h*h,h*u,h*v,w/a];
 if(new Set(marks).size!==4||marks.some(x=>x<=0n)||abc.some(x=>x<=0n))return null;
 for(const x of marks)if(!square(abc.reduce((s,A)=>s*(1n+A*x),1n)))throw Error('mark');
 return {abc:abc.map(String),marks:marks.map(String)};
}
function controls(){
 const res=[];let exact=0,maxDigits=0;
 for(let h=3;h<=23;h+=2)for(let m=0;m<=3;m++){
  const row=fixedHeightFamily(h,m);for(let k=-2;k<=2;k++){
   const j=row.start+BigInt(k)*row.a;if(j>1300n||j< -1300n)continue;
   const out=concrete(row,j);if(!out)continue;
   const digits=out.abc[2].length;maxDigits=Math.max(digits,maxDigits);exact++;
   if(digits<=35)res.push({h,m,k,j:String(j),...out});
  }
 }
 return {exact,maxDigits,shortExamples:res};
}
console.log(JSON.stringify(controls(),null,2));
