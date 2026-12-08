"use strict";
function exactCeilings(groups, blocks, certificate, verify, elliptic, verifyElliptic, primitive, extra) {
  verify(certificate);
  const certified=new Set(certificate.done);
  const ec=elliptic.certificate;
  if(verifyElliptic(ec.links,ec.leaf).root!==ec.prime)throw Error("elliptic root");
  certified.add(ec.prime);
  const small=[];let tested=1;
  function grow(x){
    if(x<=tested)return;
    const sieve=new Uint8Array(x+1);small.length=0;
    for(let i=2;i<=x;i++)if(!sieve[i]){small.push(i);if(i*i<=x)for(let j=i*i;j<=x;j+=i)sieve[j]=1;}
    tested=x;
  }
  function prime(p){
    if(!Number.isSafeInteger(p)||p<2)throw Error("trial range");grow(Math.max(16000,2**Math.ceil(Math.log2(Math.sqrt(p)+1))));
    for(const q of small){if(q*q>p)return true;if(p%q===0)return p===q;}return true;
  }
  const rows=[];
  for(const group of groups){
    const {S,mode,index}=group;const D=S.reduce((v,x)=>v*x,1),step=2*index;
    if(index!==D*mode)throw Error("index");
    const shape=blocks.find(b=>String(b.s)===String(S)).modes.find(x=>x.mode===mode);
    const entire=primitive(S,mode);let adj=entire;
    for(const c of group.candidates){if(!certified.has(c)||adj%BigInt(c)!==0n)throw Error("uncertified explicit divisor");adj/=BigInt(c);}
    if(String(adj)!==group.terminal)throw Error("numeric factorization");
    let first=Math.ceil(shape.lower/step);
    // Integer k starts directly beyond the checked p range; including a possible
    // already-tested boundary class only weakens the upper bound.
    let known=[...new Set([...group.candidates,...shape.hits.map(String)])];
    if(S[0]===7&&S[1]===11){
      first=10000001;if(mode===1){if(extra.gcd_after!=="1"||extra.residual!==String(entire)||extra.hits.length)throw Error("stride");first=Number(extra.end_multiplier)+1;}
    }
    let r=entire;
    for(const c of known){if(!certified.has(c)&&!(Number(c)<1000000000&&prime(Number(c))))throw Error("unverified computed divisor");
      if(r%BigInt(c)!==0n)throw Error("not divisor");while(r%BigInt(c)===0n)r/=BigInt(c);}
    let product=1n,k=first,count=0,last=0;
    for(;;k++){
      const p=step*k+1;
      if((p%5!==1&&p%5!==4)||!prime(p)||known.includes(String(p)))continue;
      const trial=product*BigInt(p);if(trial>r){last=p;break;}
      product=trial;count++;
    }
    rows.push({S,mode,index,first_multiplier:first,certified_explicit:known,residual:String(r),ordered_prime_cap:count,
      total_cap:known.length+count,first_overflow_prime:last,admissible_prime_product:String(product)});
  }return rows;
}
if(typeof module!=="undefined")module.exports={exactCeilings};
