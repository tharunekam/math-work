function prothOriginals(z,wanted=12){let C=BigInt(z.crt),M=BigInt(z.modulus),a=M.toString(2).length+25,rad=1n<<BigInt(a);
 function pow(x,e,n){let u=1n;while(e){if(e&1n)u=u*x%n;x=x*x%n;e>>=1n}return u}
 function eg(a,b){if(!b)return [a,1n,0n];let [d,x,y]=eg(b,a%b);return [d,y,x-a/b*y]}
 let inv=eg(rad,M)[1],k=((C-1n)*inv%M+M)%M;if(!(k%2n))k+=M;const roots=[],s=[];
 for(let q=2;q<3000;q++)if(s.every(p=>p*p>q||q%p!==0))s.push(q);
 const primes=s.map(BigInt);for(let j=0;j<50000&&roots.length<wanted;j++,k+=2n*M){
  if(k>=rad)throw Error("Proth size");const m=k*rad+1n;if(primes.some(q=>m%q===0n))continue;
  for(const g of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){let b=pow(g,(m-1n)/2n,m);if(b===m-1n){if(m%M!==C||!(k>0n&&k%2n===1n))throw Error("progression");roots.push({m:String(m),k:String(k),a,base:String(g),candidate_ordinal:j});break}if(b!==1n)break}
 }if(roots.length!==wanted)throw Error("insufficient");return roots
}
if(require.main===module)console.log(JSON.stringify(prothOriginals(require('./screen.json'),16)));
