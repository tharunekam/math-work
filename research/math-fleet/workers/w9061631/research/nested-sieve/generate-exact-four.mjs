import {writeFileSync} from "node:fs";
const moduli=[11,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127];
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function power(a,b,n){let r=1n;while(b){if(b&1n)r=r*a%n;a=a*a%n;b>>=1n;}return r;}
function factors(n){let z=BigInt(n),f=[];for(let p=2n;p*p<=z;p++){if(z%p)continue;let e=0;while(z%p===0n){z/=p;e++;}f.push([p,e]);}if(z>1n)f.push([z,1]);return f;}
function certificate(B){
  const periods=[278460,...moduli];for(let d=1;d<=B;d++)periods.push(d,5*d);
  const fact=new Map();for(const d of periods)for(const [q,e] of factors(d))fact.set(q,Math.max(fact.get(q)||0,e));
  let F=1n;for(const [q,e] of fact)F*=q**BigInt(e);
  const s=131n;if(gcd(s,F)!==1n)throw Error("chosen multiplier not coprime");
  F*=5n;fact.set(5n,(fact.get(5n)||0)+1);
  let start=1n;while((1n+F*start+4n)%(5n*s))start++;
  for(let multiple=start;;multiple+=s){
    const p=1n+F*multiple;if(power(2n,p-1n,p)!==1n)continue;
    const proof=[];let impossible=false;
    for(const [q,e] of [...fact].sort(([x],[y])=>x<y?-1:1)){
      let a=2n;for(;a<200n;a++)if(power(a,p-1n,p)===1n&&gcd(power(a,(p-1n)/q,p)-1n,p)===1n)break;
      if(a===200n){impossible=true;break;}proof.push([Number(q),e,Number(a)]);
    }
    if(impossible)continue;
    if(F*F<=p||(p-1n)%F!==0n)throw Error("insufficient factored part");
    if(periods.some(d=>p%BigInt(d)!==1n%BigInt(d)))throw Error("wrong congruence");
    for(let d=1;d<=B;d++)for(let s=1;s<=B;s++){
      const D=BigInt(d),S=BigInt(s);
      if((S*p+1n)%D===0n&&((D+1n)%(5n*S)===0n||(p+D)%(5n*S)===0n))throw Error("fail");
    }
    let first=0;for(let u=1;u<=Number(s);u++)if((BigInt(u)*p+1n)%4n===0n&&(p+4n)%(5n*BigInt(u))===0n){first=u;break;}
    if(!first)throw Error("second witness absent");
    return {B,firstSecondMultiplierAtFour:first,canonicalWitnessMultiplier:Number(s),prime:p.toString(),knownFactor:F.toString(),cofactor:multiple.toString(),pocklington_q_exponent_base:proof};
  }
}
const samples=[5,20,50,100].map(certificate);
writeFileSync(process.argv[2],JSON.stringify({method:"Pocklington with fully factored knownFactor and knownFactor^2>p",samples},null,2)+"\n");
