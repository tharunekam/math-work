'use strict';
function run(){const N=64;const K=1000000n;let Ls=[],Zs=[],rows=[],prod=1n;
 for(let j=0;j<N;j++){let t=BigInt(Math.ceil(1e6*2**((65+j)/48))),u=BigInt(Math.ceil(1e6*2**(-(128+j)/80)));
 if(t**48n<K**48n*2n**BigInt(65+j)||u**80n*2n**BigInt(128+j)<K**80n)throw Error('dyadic root');
 let T=Number(t)/1e6,l=BigInt(Math.ceil(1e6*(1+Math.sqrt(1+4*(T+1/T)))/2));if(t*(l*l-K*l)<K*(t*t+K*K))throw Error('spectral root');
 prod*=l**3n*(K+u)**5n;rows.push([Number(t),Number(l),Number(K+u)]);}
 if(prod**100n>=2n**BigInt(8*N*73)*K**BigInt(8*N*100))throw Error('seventy-three hundredths exponent');let cases=0;
 const spread=(x)=>{let v=0n,i=0n;while(x){if(x&1n)v|=1n<<(2n*i);x>>=1n;i++;}return v;};
 function elementary(w){let e=[1n];for(let x of w){e.push(0n);for(let i=e.length-1;i;i--)e[i]+=x*e[i-1];}return e;}
 function moment(e,d){let v=0n,h=1n;for(let k=0;k<e.length;k++){if(k)h*=BigInt(d+k-1);v+=h*e[k];}return v;}
 for(let R=3;R<=10;R++){const M=1n<<BigInt(R),mask=M-1n,out=new Set();for(let X=1n;X<M;X+=2n){let T=[];for(let i=0;i<R;i++)if((X>>BigInt(i))&1n)T.push(M<<BigInt(i));const N=moment(elementary(T),3);let e=[1n],p=0n;for(let j=R;j<3*R;j++){
 let b=1n<<BigInt(j);if(((N-moment(e,1))&b)===0n)continue;p|=b;e.push(0n);for(let k=e.length-1;k;k--)e[k]+=b*e[k-1];}
 let Y=(p>>BigInt(R))&mask,Z=(p>>BigInt(2*R))&mask,f=(3n*X)/M-3n*X*X-6n*spread(X)+spread(3n*X);
 if(Y!==3n*X%M||Z!==(f&mask)||out.has(Z.toString()))throw Error('literal word identity');out.add(Z.toString());cases++;}}
 return {scale:Number(K),tableColumns:['upper_t','upper_r','upper_Z'],exactRows:rows,productDigits:prod.toString().length,comparison:'product^100 < 2^37376 * 1000000^51200',literalGreedyChecks:cases,leastExponentSamples:[3,10],uniformEntropyRate:'73/100'};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
