function replay(){
 const Q=1361363,A=680681,E=680680,LIMIT=2000000;
 const assert=x=>{if(!x)throw Error("certificate failure")};
 const prime=n=>{if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true};
 const power=(b,e,m)=>{let z=1n;b%=m;while(e){if(e&1n)z=z*b%m;e>>=1n;b=b*b%m}return z};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 assert(prime(Q)&&prime(A)&&E===8*5*7*11*13*17);
 const least=new Int32Array(LIMIT),primes=[];
 for(let i=2;i<LIMIT;i++){if(least[i]===0){least[i]=i;primes.push(i)}for(const l of primes){if(l>least[i]||i*l>=LIMIT)break;least[i*l]=l}}
 const factors=[];
 for(const l of primes){if(l===2||power(BigInt(Q),BigInt(E),BigInt(l))!==1n)continue;assert(prime(l)&&l!==Q);let v=1;while(power(BigInt(Q),BigInt(E),BigInt(l)**BigInt(v+1))===1n)v++;factors.push([l,v])}
 assert(factors.length===105&&power(BigInt(Q),BigInt(E),32n)===1n&&power(BigInt(Q),BigInt(E),64n)!==1n);
 const D=factors.reduce((p,[l,v])=>p*BigInt(v+1),1n),B=14n*D,T=2n*BigInt(Q)+2n,cap=(2n*B-T-1n)/(2n*BigInt(Q));
 assert(T+2n*BigInt(Q)*BigInt(LIMIT)<B&&T+2n*BigInt(Q)*cap<2n*B&&2n*B<=T+2n*BigInt(Q)*(cap+1n)&&2n**90n<=cap);
 const p=15834719,M=17n*360360n;
 assert(prime(p)&&p!==Q&&(2n*power(BigInt(Q),BigInt(A),M)*BigInt(p)+2n*BigInt(Q))%M===0n&&BigInt(p)<=cap);
 let P=8n,checks=0;
 for(let l=5;l<60;l++){if(!prime(l))continue;P*=BigInt(l);const cs=[0n,1n,2n].map(t=>3n+2n*P*t).filter(r=>r%6n===5n);assert(cs.length===1&&gcd(cs[0],6n*P)===1n&&gcd((cs[0]-1n)/2n,3n*P)===1n);checks++}
 return {q:Q,a:A,e:E,limit:LIMIT,factors,divisor_product_count:String(D),lower_small:String(B),lower_large:String(2n*B),cap:String(cap),wheel_prime:p,crt_checks:checks};
}
console.log(JSON.stringify(replay()));
