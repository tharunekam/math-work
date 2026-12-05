'use strict';
function gcd(x,y){while(y)[x,y]=[y,x%y];return x}
function check(m){let one=0,three=0;const M=(1n<<BigInt(m))-1n;const E=Array.from({length:m},(_,i)=>1n<<BigInt(i)),bits=new Set(E.map(String));for(let a=2;a<m;a+=2)for(let c=a+2;c<m;c+=2){if(gcd(c-a,m)!==2)continue;let h=((E[a]+E[c]-1n)*E[m-1])%M;let count=0;for(const k of E){let other=(((h+1n-h*k)%M)+M)%M;if(bits.has(String(other)))count++}let extra=(3*a)%m===0&&(2*a)%m===c;if(count!==(extra?3:1))throw Error('parity check');if(extra)three++;else one++}return {m,one,three};}
const rows=[];for(let m=6;m<=170;m+=4)rows.push(check(m));
if(typeof module!=='undefined')console.log(JSON.stringify(rows,null,2));
