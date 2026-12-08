function checkScreen(z){
 function isPrime(q){if(q<2)return false;for(let j=2;j*j<=q;j++)if(q%j===0)return false;return true}
 const C=BigInt(z.crt),M=BigInt(z.modulus),moduli=new Set;let product=1n,euler=1n;
 const o=new Uint8Array(z.L),s=new Uint8Array(z.L);for(let j=0;j<z.L;j++){if(j%3===0)o[j]=1;else s[j]=1}
 for(const row of z.selected){const q=row.q,P=row.period;if(!isPrime(q)||moduli.has(q)||!(row.m>0&&row.m<q)||row.m*row.m%q!==row.m2||Number(C%BigInt(q))!==row.m||z.L%P)throw Error("congruence");
  moduli.add(q);product*=BigInt(q);euler*=BigInt(q-1);let a=0,b=1,oc=0,sc=0;
  for(let j=0;j<P;j++){if(j&&a===0&&b===1)throw Error("nonminimal period");
   if((row.m2+2-a)%q===0)for(let i=j;i<z.L;i+=P){if(o[i])oc++;o[i]=0}
   if((row.m2+9-a*a)%q===0)for(let i=j;i<z.L;i+=P){if(s[i])sc++;s[i]=0}
   [a,b]=[b,(a+b)%q]}if(a!==0||b!==1||row.ordinary_removed!==oc||row.squared_removed!==sc)throw Error("period or count")}
 if(product!==M||euler!==BigInt(z.totient)||C<=0||C>=M)throw Error("CRT product");let ordinary=[],square=[];for(let j=0;j<z.L;j++){if(o[j])ordinary.push(j);if(s[j])square.push(j)}
 if(ordinary.join()!==z.ordinary_indices.join()||square.join()!==z.squared_indices.join())throw Error("survivors");return {period:z.L,primes:moduli.size,ordinary,squared:square,coefficient_numerator:2*ordinary.length+square.length,coefficient_denominator:z.L,exit:0}
}
if(require.main===module) console.log(JSON.stringify(checkScreen(require('./screen.json'))));
module.exports={checkScreen};
