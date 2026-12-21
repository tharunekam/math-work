import {writeFileSync} from "node:fs";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function pow(a,b,m){let x=1n;for(;b;b>>=1n){if(b&1n)x=x*a%m;a=a*a%m;}return x;}
function prime(n){if(n<2)return false;for(let t=2;t*t<=n;t++)if(n%t===0)return false;return true;}
function build(q){
  if(!prime(q)||q%4!==3||q<=127)throw Error("invalid prescribed least multiplier");
  const powers=[];let M=1n;
  for(let t=2;t<q;t++)if(prime(t)){
    let y=t,e=1;while(y*t<q){y*=t;e++;}
    powers.push([t,e+(t===5?1:0)]);M*=BigInt(y);
  }
  const F=5n*M, Q=BigInt(q);
  let j=1n;while((1n+M*j)%Q!==0n)j++;
  for(let attempt=0;attempt<20000;attempt++,j+=Q){const p=1n+F*j;if(pow(2n,p-1n,p)!==1n)continue;
    const proof=[];let ok=true;
    for(const [r,e] of powers){let chosen=0n;const available=[Q,...Array.from({length:q+256},(_,i)=>BigInt(i+2))];
      for(const a of available){if(pow(a,(p-1n)/BigInt(r),p)!==1n&&gcd(pow(a,(p-1n)/BigInt(r),p)-1n,p)===1n&&pow(a,p-1n,p)===1n){chosen=a;break;}}
      if(!chosen){ok=false;break;}proof.push([r,e,Number(chosen)]);}
    if(!ok)continue;
    if(F*F<=p||p%278460n!==1n)throw Error("invalid progression or Pocklington bound");
    for(let k=1;k<=q;k++){const z=BigInt(k),v=(z*p+1n)%4n===0n&&(p+4n)%(5n*z)===0n;if(v!==(k===q))throw Error("incorrect least multiplier");}
    return {q,prime:String(p),knownFactor:String(F),cofactor:String(j),pocklington_q_exponent_base:proof};
  }
  throw Error("no certified candidate within 20000 trials");
}
const examples=[131,139,251,503,1019].map(build);
writeFileSync(process.argv[2],JSON.stringify({examples},null,2)+"\n");
