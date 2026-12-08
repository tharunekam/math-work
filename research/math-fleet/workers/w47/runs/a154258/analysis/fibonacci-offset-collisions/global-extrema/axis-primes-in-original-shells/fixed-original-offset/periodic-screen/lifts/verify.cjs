function verifyExtension(first,cert){
 function pair(k,q){if(k===0n)return [0,1];const [a,b]=pair(k/2n,q),x=a*((2*b-a+q)%q)%q,y=(a*a+b*b)%q;return k%2n?[y,(x+y)%q]:[x,y]}
 function prime(p){if(p<2)return false;for(let t=2;t*t<=p;t++)if(p%t===0)return false;return true}
 let ord=first.ordinary_indices.map(BigInt),sq=first.squared_indices.map(BigInt),L=BigInt(first.L),M=BigInt(first.modulus),C=BigInt(first.crt),all=[...first.selected],used=new Set(all.map(o=>o.q)),checked=0;
 for(const row of cert.steps){const N=BigInt(row.period),mNew=BigInt(row.modulus),cNew=BigInt(row.crt);if(N!==L*BigInt(row.mult)||row.mult<2||cNew%M!==C||cNew<0n||cNew>=mNew)throw Error("lift arithmetic");
  const lo=[],ls=[];for(let i=0;i<row.mult;i++){for(const k of ord)lo.push(k+BigInt(i)*L);for(const k of sq)ls.push(k+BigInt(i)*L)}
  for(const t of row.additional){const {q,m2,m,period:P}=t;const [f,g]=pair(BigInt(P),q);if(used.has(q)||!prime(q)||m<=0||m>=q||m*m%q!==m2||cNew%BigInt(q)!==BigInt(m)||N%BigInt(P)||f!==0||g!==1)throw Error("invalid prime or Fibonacci period");used.add(q);all.push(t);M*=BigInt(q)}
  function remains(k,type){for(const t of row.additional){const q=t.q,v=pair(k%BigInt(t.period),q)[0];checked++;const p=type?t.m2+9-v*v:t.m2+2-v;if(p%q===0)return false}return true}
  ord=lo.filter(k=>remains(k,0));sq=ls.filter(k=>remains(k,1));if(ord.map(String).join()!==row.ordinary.join()||sq.map(String).join()!==row.square.join()||mNew!==M)throw Error("lost index");L=N;C=cNew;
  const expect=[4n,L/2n-4n,L/2n+4n,L-4n];if(ord.join()!==[3n,L-3n].join()||sq.join()!==expect.join())throw Error("not six survivors")}
 if(cert.final_period!==String(L)||cert.final_crt!==String(C)||cert.final_modulus!==String(M)||all.length!==cert.total_primes)throw Error("final manifest");
 const U=first.selected.map(o=>o.q).sort((a,b)=>a-b).reduce((a,b)=>a<=Math.max(...used)?a*b:a,1);if(U*U>Number.MAX_SAFE_INTEGER)throw Error("integer limit");let a=0,b=1,pass=0;const cu=Number(C%BigInt(U)),m2=cu*cu%U,small=[];
 function reject(t,i,line,d){if(!used.has(t))return;pass++;for(const row of first.selected){const q=row.q,F=line===2?0:pair(BigInt(i),q)[0],v=line===2?row.m2+d:line===1?row.m2+9-F*F:row.m2+2-F;if((v-t)%q!==0)return}small.push([t,i,line])}
 for(let i=0;i<first.L;i++){if(i%3===0)reject((m2+2-a+U)%U,i,0,0);else reject(((m2+9-a*a)%U+U)%U,i,1,0);[a,b]=[b,(a+b)%U]}
 if(a||b!==1)throw Error("initial projection");for(const d of [6,4,2,-24,-54])reject(((m2+d)%U+U)%U,0,2,d);if(small.length)throw Error("unsettled small prime: "+small[0]);
 return {steps:cert.steps.length,distinct_prime_moduli:all.length,final_period:String(L),new_modular_evaluations:checked,ordinary:ord.map(String),squared:sq.map(String),small_prime_filter_modulus:U,small_prime_filter_hits:pass,remaining_small_primes:small.length,first_new_ordinary:String(L-3n),first_new_squared:String(L/2n-4n),exit:0}
}
if(require.main===module)console.log(JSON.stringify(verifyExtension(require('../screen.json'),require('./'+process.argv[2]))));
