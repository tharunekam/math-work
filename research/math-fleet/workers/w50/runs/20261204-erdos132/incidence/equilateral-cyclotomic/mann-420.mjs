const PH=new Map();
function cyclo(n){if(PH.has(n))return PH.get(n);
 let p=Array(n+1).fill(0);p[n]=1;p[0]=-1;
 for(let v=1;v<n;v++)if(n%v===0){const q=cyclo(v),out=Array(p.length-q.length+1).fill(0);
   for(let j=out.length-1;j>=0;j--){const c=p[j+q.length-1];out[j]=c;
   if(c)for(let i=0;i<q.length;i++)p[j+i]-=c*q[i]}
   if(p.some(x=>x!==0))throw Error('inexact cyclotomic division');p=out;}
 PH.set(n,p);return p;
}

function angularExceptionCensus(){
 const n=420,q=3361; // prime; q-1=8*420
 const gcd=(a,b)=>b?gcd(b,a%b):a,mod=(z,y)=>(z%y+y)%y;
 function prime(p){for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
 if(!prime(q))throw Error('bad witness prime');
 let t=2;
 for(;;t++){let v=1,order=0; do{v=v*t%q;order++}while(v!==1);if(order===n)break;if(t===q)throw Error('no root');}
 const pow=Array(n).fill(1);for(let i=1;i<n;i++)pow[i]=pow[i-1]*t%q;
 const terms=(B,A,C)=>[[1,2*A],[1,B+2*A],[-1,C],[-1,B+C],
  [1,105+A],[-1,105+B+A],[-1,105+A+C],[1,105+B+A+C]];
 const P=cyclo(n);
 const table=Array.from({length:n},(_,k)=>{const s=Array(n).fill(0);s[k]=1;
  for(let j=n-P.length;j>=0;j--){const c=s[j+P.length-1];if(c)for(let m=0;m<P.length;m++)s[j+m]-=c*P[m];}
  return s.slice(0,P.length-1);});
 let bins=0;const out=[];
 for(const b of [42,70,126,294,350,378])for(let a=0;a<n;a++)for(let c=0;c<n;c++){
  const terms_=terms(b,a,c);if(mod(terms_.reduce((s,[v,k])=>s+v*pow[mod(k,n)],0),q)!==0)continue;bins++;
  if(!table[0].every((_,i)=>terms_.reduce((s,[v,k])=>s+v*table[mod(k,n)][i],0)===0))continue;
  const phase=mod(a+105,n);
  out.push([b,a,c,phase,n/gcd(n,phase)]);
 }
 return {modulus:n,prime:q,primitiveRoot:t,modularSurvivors:bins,exact:out};
}
console.log(JSON.stringify(angularExceptionCensus(),null,2));
