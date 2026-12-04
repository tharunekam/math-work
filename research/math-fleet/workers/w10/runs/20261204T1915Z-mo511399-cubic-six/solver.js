
function sqrtExact(n){if(n<0n)return null;if(n<2n)return n;let s=BigInt(Math.floor(Math.sqrt(Number(n))));while(s*s>n)s--;while((s+1n)*(s+1n)<=n)s++;return s*s===n?s:null;}
function gcd(x,y){while(y){const z=x%y;x=y;y=z;}return x;}
function sf(n){let d=1,q=1;for(let p=2;p*p<=n;p++){let k=0;while(n%p===0){n/=p;k++;}if(k%2)d*=p;q*=p**Math.floor(k/2);}if(n>1)d*=n;return[d,q];}
function prep(xs){let e=[1,0,0,0,0,0];for(const x of xs)for(let j=5;j>0;j--)e[j]+=x*e[j-1];if(e.some(x=>!Number.isSafeInteger(x)))throw Error("unsafe elementary sum");return{xs,e,E:e.map(BigInt)};}
function construct(rec,a,classes){
 const {xs,e,E}=rec,S=e[1],aa=BigInt(a),a3=aa**3n,a6=a3*a3;
 let K=1,d=1,q=1;
 for(const x of xs){K*=1+a*x;const [dd,qq]=classes[x],g=gcd(d,dd);d=(d/g)*(dd/g);q*=qq*g;}
 if(!Number.isSafeInteger(K)||BigInt(d)*BigInt(q)**2n!==BigInt(K))throw Error("unsafe squareclass");
 const numerator=8192n*BigInt(K);
 let cube=Math.ceil(Math.cbrt(8192*K/(a*a*a)));
 while(BigInt(cube)**3n*a3<numerator)cube++;
 while(cube>0&&BigInt(cube-1)**3n*a3>=numerator)cube--;
 const T=Math.max(8*S,128,cube),min=Math.max(...xs)+1;
 const zmin=Math.ceil(Math.sqrt((a*min+1)/d)),zmax=Math.floor(Math.sqrt((a*(T-1)+1)/d));
 let attempts=0,split=0;const hits=[],near=[];
 for(let z=zmin;z<=zmax;z++){
  if((d*z*z-1)%a!==0)continue;const t=(d*z*z-1)/a;if(t<min||t>=T)continue;
  const tt=BigInt(t),U2=-(E[1]+tt),b8=4n*(E[2]+E[1]*tt)-(E[1]+tt)**2n,R=BigInt(d)*BigInt(q)*BigInt(z);
  for(const sign of [-1n,1n]){
   attempts++;const W=8n-4n*aa*U2+aa*aa*b8+8n*sign*R,den=W*W-64n*a6*E[5]*tt;
   if(den<=0n)continue;
   const nc=16n*a3*W+64n*a6*(E[3]+tt*E[2])+8n*a6*U2*b8;
   if(nc<aa*(aa+1n)*(aa+2n)*den||nc%den!==0n)continue;
   const na=2n*a3*b8*W+64n*a6*(E[5]+tt*E[4]);if(na%den!==0n)continue;
   const C=nc/den,A=na/den;if(C%aa)continue;
   const sum=A-aa,prod=C/aa;if(sum<2n*aa+3n)continue;
   const sd=sqrtExact(sum*sum-4n*prod);if(sd===null||(sum-sd)%2n)continue;
   const b=(sum-sd)/2n,c=(sum+sd)/2n;if(b<=aa||c<=b)continue;
   split++;const scale=sqrtExact(den);
   if(scale===null){near.push({abc:[String(aa),String(b),String(c)],x:xs.concat(t),den:String(den)});continue;}
   const marks=xs.concat(t),y=marks.map(x=>sqrtExact((aa*BigInt(x)+1n)*(b*BigInt(x)+1n)*(c*BigInt(x)+1n)));
   if(y.some(x=>x===null))throw Error("invalid positive construction");
   hits.push({abc:[String(aa),String(b),String(c)],x:marks,y:y.map(String),scale:String(scale),sign:String(sign),z});
  }
 }
 return {attempts,split,hits,near,bound:T};
}
return{prep,sf,construct,sqrtExact};