import { readFileSync } from 'node:fs';

// Evaluate a homogeneous polynomial in exact integer coordinates. Newton lifting
// is only an optimization: both endpoints are sign-checked after each lift.
function cfSearch(F0,digits){
const F=F0.map(BigInt),abs=x=>x<0n?-x:x,sgn=x=>x<0n?-1:x>0n?1:0;
const floor=(a,b)=>{if(b<0n){a=-a;b=-b;}const q=a/b;return a%b<0n?q-1n:q;};
// Coefficients are in increasing degree in x.
const ev=(f,x,d)=>{let n=0n,v=1n;for(let i=f.length-1;i>=0;i--){n=n*x+f[i]*v;v*=d;}return n;};
const der=F.slice(1).map((v,k)=>v*BigInt(k+1));
const bound=2n+F.slice(0,4).reduce((m,x)=>m>abs(x)?m:abs(x),0n)/abs(F[4]);
const d=64n,br=[];for(let k=-bound*d;k<bound*d;k++){const e=ev(F,k,d),t=ev(F,k+1n,d);if(!e||!t)throw Error('rational grid root');if(sgn(e)!==sgn(t))br.push([k,k+1n]);}
// For denominators up to B, the enclosing dyadic interval has width < 2^-100/B².
const B=10n**BigInt(digits),nGoal=2*B.toString(2).length+100,D=1n<<BigInt(nGoal),P=1000003n,Pf=F.map(x=>x%P);
const results=[];for(const interval of br){let [l,h]=interval,sd=d;const sig=sgn(ev(F,l,sd));
  for(let i=0;i<60;i++){const mid=l+h;sd*=2n;l*=2n;h*=2n;if(sgn(ev(F,mid,sd))===sig)l=mid;else h=mid;}
  // Double the precision of the root approximation; ignore its last ten guard bits.
  let q=sd.toString(2).length-1,x=l;
  while(q<nGoal){const next=Math.min(nGoal,2*q-10),dd=1n<<BigInt(next);x<<=BigInt(next-q);let steps=0;
    for(;;){const N=ev(F,x,dd),deriv=ev(der,x,dd),diff=floor(N,deriv);if(abs(diff)<=1n)break;x-=diff;if(++steps>20)throw Error('Newton');}
    while(sgn(ev(F,x,dd))!==sig)x--;
    while(sgn(ev(F,x+1n,dd))===sig)x++;
    q=next;
  }
  if(sgn(ev(F,x,D))!==sig||sgn(ev(F,x+1n,D))===sig)throw Error('root enclosure');
  // Walk the two exact rational continued fractions together. A disagreement
  // before the first denominator beyond B makes the run fail closed.
  let L=x,M=D,H=x+1n,K=D,a0=0n,a1=1n,b0=1n,b1=0n,ct=0,mct=0,feasible=[];
  while(M&&K){const a=floor(L,M),b=floor(H,K);if(a!==b)throw Error('ambiguous rational enclosure');
    const r=a*a1+a0,t=a*b1+b0;if(t>B)break;ct++;if((ev(Pf,r%P,t%P)-1n)%P===0n){mct++;if(ev(F,r,t)===1n)feasible.push([String(r),String(t)]);}
    [a0,a1]=[a1,r];[b0,b1]=[b1,t];[L,M]=[M,L-a*M];[H,K]=[K,H-b*K];
  }
  if(!M||!K)throw Error('insufficient enclosure');
  results.push({bracket:interval.map(String),convergents:ct,passedPrime:mct,solutions:feasible});
}
return {digits,grid:64,results};
}

// Descartes variations on Möbius transforms certify all possible root intervals
// of F, F+1 and F-1. Coefficient signs also bound the derivative on them.
function cfPrerequisites(U,intervals,grid=64){
const F=U.map(BigInt),d=BigInt(grid),C=[[1n],[1n,1n],[1n,2n,1n],[1n,3n,3n,1n],[1n,4n,6n,4n,1n]];
function subst(f,A,B,Cc,D){let n=f.length-1,o=Array(n+1).fill(0n);for(let i=0;i<=n;i++)for(let k=0;k<=i;k++)for(let l=0;l<=n-i;l++)o[k+l]+=f[i]*C[i][k]*B**BigInt(k)*A**BigInt(i-k)*C[n-i][l]*D**BigInt(l)*Cc**BigInt(n-i-l);return o;}
const pts=intervals.flat().map(BigInt);const regions=[[pts[0],-1n,d,0n],...pts.slice(0,-1).map((a,i)=>[a,pts[i+1],d,d]),[pts.at(-1),1n,d,0n]];
const V=f=>{const s=f.filter(a=>a!==0n).map(a=>a>0n);return s.slice(1).filter((v,i)=>v!==s[i]).length};
const trace=[];for(const v of [-1n,0n,1n]){const f=F.slice();f[0]-=v;const s=regions.map(r=>V(subst(f,...r)));if(!s.every((n,i)=>n===(i%2)))throw Error('unresolved Descartes counts '+s);trace.push(s);}
const der=F.slice(1).map((x,i)=>x*BigInt(i+1)),signs=[];for(const [i,r]of regions.entries()){if(i%2===0)continue;const a=der.slice();a[0]-=2n;const b=der.slice();b[0]+=2n;const va=subst(a,...r),vb=subst(b,...r);
if(va.every(x=>x>0n))signs.push(1);else if(vb.every(x=>x<0n))signs.push(-1);else throw Error('no derivative bound');
}
for(const n of pts){const value=F.reduce((sum,a,i)=>sum+a*n**BigInt(i)*d**BigInt(4-i),0n);if(value>=-(d**4n)&&value<=d**4n)throw Error('boundary meets |F|≤1');}
return {levelVariations:trace,derivativeSigns:signs};
}

const digits=Number(process.argv[2]||10000);
if (!Number.isSafeInteger(digits)||digits<1) throw Error('expected positive integer precision');
const forms={"4":["-44063","-1012688","-143940","-1570784","-8986268"],"9":["1347937","899612","-3008190","-228124","-597503"]}, positive=["-1000","1000","2000","-1000","2001"];
const c=cfSearch(positive,10);
if (!c.results.some(r=>r.solutions.some(([s,t])=>s==='1'&&t==='2'))) throw Error('positive control failed');
const result={};
for (const [which,u] of Object.entries(forms)) {
  const scan=cfSearch(u,digits);
  const prereq=cfPrerequisites(u,scan.results.map(r=>r.bracket));
  if (u[4]==='1') throw Error('unexpected solution at infinity');
  result[which]={...scan,...prereq};
}
if (process.argv.includes('--check')) {
  const expected=JSON.parse(readFileSync(new URL('./cf-10000.json',import.meta.url),'utf8'));
  if (JSON.stringify(result)!==JSON.stringify(expected)) throw Error('receipt mismatch');
}
console.log(JSON.stringify(result,null,2));
