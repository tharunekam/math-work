'use strict';
function verify(rows){
 function pow(b,e,n){let z=1n;for(const bit of e.toString(2)){z=z*z%n;if(bit==='1')z=z*b%n;}return z;}
 function prime(n){if(n<2n||n>=1000000000n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true;}
 let n=1024n,trial=0,certified=0;
 for(const row of rows){
   const p=BigInt(row.p),q=(p-1n)/2n;
   if(p!==2n*q+1n||p<4n*n-1n||p>=6n*n-6n)throw Error('cover interval at '+n);
   if(row.trial){if(!prime(q)||!prime(p))throw Error('composite in small interval');trial++;}
   else{
     if(!Number.isSafeInteger(row.e)||row.e<1||row.e>100000)throw Error('two-part exponent');
     const f=1n<<BigInt(row.e),b=BigInt(row.base);
     if((q-1n)%f||f*f<=q||pow(b,(q-1n)/2n,q)!==q-1n)throw Error('Proth certificate');
     if(q<5n||p%3n===0n||q*q<=p||pow(2n,q,p)!==p-1n)throw Error('safe prime certificate');
     certified++;
   }
   n=(p+1n)/4n+1n;
 }
 return {first:'1024',last:String(n-1n),safePrimes:rows.length,trial,orderCertificates:certified,rootLeanVerdict:null};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
