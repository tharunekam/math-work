// Node.js 18+. Exact continued fractions for the two real roots of the j=19 quartic.
function quarticConvergents(F0,a0,H,rhs){const F=F0.map(BigInt),evaluate=(u,t)=>u.reduce((c,k)=>c*t+k,0n);
 const B=(n,k)=>BigInt([[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1]][n][k]);
 const step=(f,a)=>{const out=[];for(let k=0;k<=4;k++){let s=0n;for(let j=k;j<=4;j++)s+=f[4-j]*B(j,k)*a**BigInt(j-k);out.push(s);}return out;};
 let p1=1n,p0=0n,q1=0n,q0=1n,c=F,n=0,largest=0n,close=null,found=[];
 let a=BigInt(a0),target=new Set(rhs.map(String));
 while(true){const s=a*p1+p0,t=a*q1+q0;if(t>H)break;const h=evaluate(c,a);
 if(h>0n&&(close===null||h<close))close=h;if(target.has(String(h)))found.push([s.toString(),t.toString(),h.toString()]);
 [p0,p1,q0,q1]=[p1,s,q1,t];n++;if(a>largest)largest=a;c=step(c,a);
 const sign=evaluate(c,1n)>0n;let lo=1n,hi=2n;while((evaluate(c,hi)>0n)===sign){lo=hi;hi*=2n;}while(lo+1n<hi){const m=(lo+hi)/2n;if((evaluate(c,m)>0n)===sign)lo=m;else hi=m;}a=lo;
 }
 return{a0,convergents:n,largestPartial:largest.toString(),smallestPositive:close.toString(),found};
}

const F=[6052,-1968,18972,-55656,-423];
const exponent=Number(process.argv[2]??1500);
if(!Number.isInteger(exponent)||exponent<1)throw Error('positive decimal exponent required');
console.log(JSON.stringify({denominatorBound:'10^'+exponent,rows:[-1,1].map(a=>quarticConvergents(F,a,10n**BigInt(exponent),[361,12996]))},null,2));
