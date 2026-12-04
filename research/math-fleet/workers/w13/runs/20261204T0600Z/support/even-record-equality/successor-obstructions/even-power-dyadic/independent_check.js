function check(){
  const W=360360n;
  const require=(x)=>{if(!x)throw Error("certificate failure")};
  const modpow=(b,e,m)=>{let r=1n;b%=m;while(e){if(e&1n)r=r*b%m;b=b*b%m;e>>=1n;}return r};
  const count=(x)=>{let c=0n;for(let d=1n;d*d<=x;d++)if(x%d===0n)c+=d*d===x?1n:2n;return c};
  const prime=x=>count(x)===2n;
  let a=17n,h=18n,p=196681n,e=2n**h,T=(a+1n)*(e+1n);
  require(prime(p));
  let low=(a+h+3n)*e;
  require((modpow(2n,a,W)*modpow(p,e,W)+T-2n)%W===0n && low>T+2n**a);
  const first={a:String(a),h:String(h),e:String(e),p:String(p),T:String(T),lower:String(low),threshold:String(T+2n**a)};
  // Check the period itself as well as independent progression members.
  require(modpow(2n,60n,15015n)===1n);
  for(let t=0n;t<100n;t++){let hh=h+60n*t,ee=2n**hh,TT=(a+1n)*(ee+1n);require((modpow(2n,a,W)*modpow(p,ee,W)+TT-2n)%W===0n && (a+hh+3n)*ee>TT+2n**a);}
  a=5n;e=3002994n;p=4324321n;T=(a+1n)*(e+1n);
  require(prime(p)&&e===2n*3n**5n*37n*167n&&prime(37n)&&prime(167n));
  const du=count(e/2n),de=count(e),plus=(a+2n)*2n**du,minus=(a+4n)*2n**(de-2n);
  require((modpow(2n,a,W)*modpow(p,e,W)+T-2n)%W===0n && 2n**a<T-2n && plus>T-2n**a && minus>T+2n**a);
  return {status:"PASS",progression_members:100,dyadic:first,even:{a:String(a),e:String(e),p:String(p),T:String(T),tau_u:String(du),tau_e:String(de),plus:String(plus),minus:String(minus)}};
}
