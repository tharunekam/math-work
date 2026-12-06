"use strict";
const Q=313986271960080721n,A=(Q-1n)/2n,M=6126120n,P0=3063059n,G=73n;
const factors=[[2n,4n],[3n,2n],...[5,7,11,13,17,19,23,29,31,37,41,43].map(x=>[BigInt(x),1n])];
function check(b){if(!b)throw Error("certificate failure");}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a;}
function pow(b,e,m){let x=1n;b%=m;while(e){if(e&1n)x=x*b%m;b=b*b%m;e>>=1n;}return x;}
function prime(n){if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true;}
check(factors.every(([l])=>prime(Number(l))));
check(factors.reduce((v,[l,e])=>v*l**e,1n)===Q-1n);
check(pow(G,Q-1n,Q)===1n&&factors.every(([l])=>gcd(pow(G,(Q-1n)/l,Q)-1n,Q)===1n));
const lo=[],hi=[];
for(let l=3;l<400000;l+=2){if(!prime(l))continue;let z=pow(Q,A,BigInt(l));if(z===1n&&lo.length<512)lo.push(l);if(z===BigInt(l)-1n&&hi.length<128)hi.push(l);if(lo.length===512&&hi.length===128)break;}
check(lo.length===512&&hi.length===128&&new Set([...lo,...hi]).size===640);
check(lo.every(l=>prime(l)&&pow(Q,A,BigInt(l))===1n)&&hi.every(l=>prime(l)&&pow(Q,A,BigInt(l))===BigInt(l)-1n));
check(pow(Q,A,128n)===1n&&pow(Q,A,256n)!==1n&&pow(Q,A,4n)===1n);
check(Q%M===1n&&prime(Number(P0))&&P0%(M/2n)===M/2n-1n);
const T=2n*Q+2n,L=9n*2n**512n,U=3n*2n**128n,cap=(L-T-1n)/2n;
check(T+2n*cap<L&&L<=T+2n*(cap+1n)&&2n**514n<=cap&&U>T+2n*(Q-1n));
check((2n*pow(Q,A,M)*P0+2n*Q)%M===0n&&P0<Q);
const result={q:String(Q),a:String(A),generator:Number(G),minus_count:lo.length,plus_count:hi.length,minus_last:lo.at(-1),plus_last:hi.at(-1),minus_lower:String(L),plus_lower:String(U),predecessor_cap:String(cap),p0:Number(P0),modulus:Number(M),v2_minus:7,threshold_check:true,minus_primes:lo,plus_primes:hi};
console.log(JSON.stringify(result));
