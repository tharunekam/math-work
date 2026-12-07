function incidenceAudit(radius=15){
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;},I=[1,0,0,1],key=x=>x.join(","),seen=new Set([key(I)]),pts=[I],D=[0],V=[],rows=[];
 for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++)if(x||y){rows.push([x,y]);if(Math.max(Math.abs(x),Math.abs(y))<=2&&gcd(x,y)===1)V.push([x,y,x*x+y*y]);}
 const trial=Array.from({length:radius+1},()=>({g:0,topNumerator:0,topDenominator:1}));let tests=0,inc=0,rowTests=0;const nb=([a,b,c,d])=>[[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]];
 function longestRun(A){let [a,b,c,d]=A;for(let l=0;l<2;l++){for(let r=0;r<2;r++){if((a>=0&&b>=0&&c>=0&&d>=0)||(a<=0&&b<=0&&c<=0&&d<=0)){
  a=Math.abs(a);b=Math.abs(b);c=Math.abs(c);d=Math.abs(d);let K=0;
  while(a!==1||b||c||d!==1){let k;if(b>=a&&d>=c){k=Math.min(a?Math.floor(b/a):Infinity,c?Math.floor(d/c):Infinity);b-=k*a;d-=k*c;}else{k=Math.min(b?Math.floor(a/b):Infinity,d?Math.floor(c/d):Infinity);a-=k*b;c-=k*d;}K=Math.max(K,k);}return K;
  }[a,b,c,d]=[b,-a,d,-c];}[a,b,c,d]=[-c,-d,a,b];}throw Error("unoriented SL2 matrix");}
 for(let j=0;j<pts.length;j++){const W=pts[j],[a,b,c,d]=W,h=D[j],K=longestRun(W),B=Math.max(...W.map(Math.abs)),best=trial[h];
  if(c)best.g=Math.max(best.g,gcd(a-1,gcd(c,d-1)));
  for(const [x,y] of rows){const p=x*a+y*c,q=x*b+y*d,den=(x*x+y*y)*(p*p+q*q)*(K+3)**2;if(!Number.isSafeInteger(den)||den<B*B)throw Error("integer row bound");rowTests++;}
  for(const [x,y,ss] of V){const p=a*x+b*y,q=c*x+d*y;for(const [u,v,tt] of V){tests++;const g=gcd(p-u,q-v);if(g<3||g*g<4*Math.max(ss,tt))continue;inc++;const num=g**4,den=ss*tt;if(!Number.isSafeInteger(num*best.topDenominator)||!Number.isSafeInteger(best.topNumerator*den))throw Error("exact integer comparison range");if(num*best.topDenominator>best.topNumerator*den){best.topNumerator=num;best.topDenominator=den;}}}
  if(h<radius)for(const P of nb(W)){const k=key(P);if(!seen.has(k)){seen.add(k);pts.push(P);D.push(h+1);}}
 }
 for(const [h,w] of trial.entries()){const e=BigInt(h+1);if(BigInt(w.g**2-2)*3n**e>20n*4n**e||BigInt(w.topNumerator)*3n**(2n*e)>6400n*BigInt(w.topDenominator)*4n**(2n*e))throw Error("stronger 4/3 integer comparison");}
 return {radius,matrices:pts.length,primitivePairs:tests,modularNonintegralIncidences:inc,rowProducts:rowTests,profiles:trial};
}
function sharpFamily(N=40){let a=1n,c=0n;const rows=[];for(let j=1;j<=N;j++){[a,c]=[10n*a+3n*c,3n*a+c];const n=a+c,k=(2n*n+1n)/3n,d=a-3n*c,W=[1n-a*n,a*a,-n*n,1n+a*n];if(a*d-c*c!==1n||n%3n!==1n||a*a%n!==k||W[0]*W[3]-W[1]*W[2]!==1n||W.some((v,i)=>(v%n+n)%n!==[1n,k,0n,1n][i]))throw Error("congruence or determinant");if(j>1&&n-k<=BigInt(16*j+7))throw Error("circular exponent not outside rays");rows.push({j,n:String(n),exponent:String(k),absoluteExponent:String(n-k),wordBound:16*j+7});}return rows;}
import {readFileSync} from "node:fs";
const expected=JSON.parse(readFileSync(new URL("./borel-census/primitive-vector-uniform-audit.json",import.meta.url),"utf8")),actual={incidences:incidenceAudit(),newExponents:sharpFamily()};if(JSON.stringify(expected)!==JSON.stringify(actual))throw Error("complete audit readback");console.log(JSON.stringify({...actual.incidences,profiles:undefined,sharpFamilyVerified:actual.newExponents.length}));
