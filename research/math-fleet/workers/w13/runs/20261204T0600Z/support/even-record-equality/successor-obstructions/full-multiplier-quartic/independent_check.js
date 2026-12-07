const assert = (x) => {if (!x) throw Error('assertion failed')};
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function tau(n){let t=0;for(let d=1;d*d<=n;d++)if(n%d===0)t+=d*d===n?1:2;return t}
function divs(n){let a=[];for(let d=1;d*d<=n;d++)if(n%d===0){a.push(d);if(d*d!==n)a.push(n/d)}return a}
let single=0,double=0,packed=0,quartic=0,overlap=0;
for(let E=1;E<=40;E++)for(let U=2;U<=25;U++){
  if(E%U===0)continue;assert(tau(E*U)>=2*tau(E));single++;
  for(let V=2;V<=25;V++){
    if(gcd(U,V)!==1||E%V===0)continue;
    let a=divs(E).flatMap(d=>[d,d*U,d*V,d*U*V]);
    assert(new Set(a).size===a.length&&a.every(d=>E*U*V%d===0));
    assert(tau(E*U*V)>=4*tau(E));double++;packed+=a.length;
  }
}
for(let v=1;v<=23;v+=2)for(let u=1;u<=24;u++){
  if(gcd(u,v)!==1)continue;
  let U=u*u+(u-v)**2,V=u*u+(u+v)**2;
  assert(gcd(U,V)===1&&U%2===1&&V%2===1&&U*V===4*u**4+v**4);
  for(let E=1;E<=31;E+=2){if(E%U===0||E%V===0)continue;assert(tau(4*E*U*V)>=12*tau(E));quartic++;if(gcd(E,U*V)>1)overlap++}
}
function modpow(a,e,m){let r=1n;a%=m;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n}return r}
const L=6126120n,phi=1105920n,P=L*1681n,H=2277754539540480n,b0=1807n,p0=59614921n,e0=24285327350669n,k0=1748543569248184n;
assert(gcd(Number(p0),Number(P))===1&&tau(Number(p0))===2);
assert(P===10298007720n&&H%72n===0n&&[L,phi,1681n,1640n].every(d=>H/72n%d===0n));
for(let h=0n;h<6n;h++){
  let b=b0+H*h, num=164n*b**4n+4n;assert(num%72n===0n);
  let e=num/72n,k=164n*b**4n+20n;
  assert(e>0n&&18n*(4n*e+1n)===k+2n&&(e-e0)%phi===0n&&(e-e0)%1640n===0n);
  assert((41n*256n*modpow(p0,4n*e,L)+k)%L===0n);
  let u=2n*modpow(p0,e,1681n)%1681n,v=b%1681n;
  assert((u*u+(u-v)**2n)%1681n===779n&&(u*u+(u+v)**2n)%1681n===1250n&&b%2n===1n&&36>22);
}
assert(164n*b0**4n+20n===k0&&(164n*b0**4n+4n)/72n===e0);
assert(tau(6*4)===2*tau(6)&&tau(2*2*3)<4*tau(2)&&tau(2*2)<4*tau(1));
console.log(JSON.stringify({double,overlap,packed,period:H.toString(),period_cases:6,prime_seed:Number(p0),modulus:Number(P),quartic,seed_exponent:Number(e0),seed_gap:Number(k0),single}));
