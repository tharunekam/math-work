// Exact finite sanity checks; not verification of asymptotic analytic theorem.
function verify(){
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const fib=n=>{if(n===0)return [0n,1n];const [a,b]=fib(Math.floor(n/2));const c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d]};
 const F=Array.from({length:513},(_,i)=>fib(i)[0]); let identities=0,strong=0,rankchecks=0,paritychecks=0;
 for(let m=2;m<=256;m++)for(let n=2;n<m;n++)if((m-n)%4===0){let d=(m-n)/2,k=(m+n)/2;if(F[m]-F[n]!==F[d]*(2n*F[k+1]-F[k]))throw Error("identity");identities++}
 for(let m=1;m<=128;m++)for(let n=1;n<=128;n++){if(gcd(F[m],F[n])!==F[gcd(m,n)])throw Error("strong");strong++}
 for(let q=2;q<=512;q++){let a=0,b=1,z=0;do{[a,b]=[b,(a+b)%q];z++}while(a);for(let j=1;j<=512;j++){if((F[j]%BigInt(q)===0n)!==(j%z===0))throw Error("rank");rankchecks++}}
 for(let K=2;K<=256;K++){let E=0,O=0;for(let i=2;i<=K;i++){if(F[i]%2n===0n)E++;else O++}let d=Math.floor(K/3),o=K-1-d;if(E!==d||O!==o)throw Error("parity");paritychecks++}
 return {identities,strong,rankchecks,paritychecks}
}
console.log(JSON.stringify(verify()));
