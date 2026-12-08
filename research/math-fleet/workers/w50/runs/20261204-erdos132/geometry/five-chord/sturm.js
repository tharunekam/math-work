'use strict';
const P=require('./projection.js');
const {C,sub,add,mul,prim,key}=P;
function signedPrimitive(p){if(!p.length)return p;return p.at(-1)>0n?prim(p):prim(p).map(x=>-x)}
function sturm(f){
  const seq=[f,signedPrimitive(f.slice(1).map((c,i)=>c*BigInt(i+1)))];
  while(seq.at(-1).length>1){
    let a=seq.at(-2),b=seq.at(-1),lb=b.at(-1),sg=lb<0n?-1n:1n;
    while(a.length>=b.length){
      const n=a.length-b.length,la=a.at(-1);
      a=signedPrimitive(sub(a.map(x=>x*lb*sg),[...Array(n).fill(0n),...b.map(x=>x*la*sg)]));
    }
    if(!a.length)break;seq.push(a.map(x=>-x));
  }
  return seq;
}
function sign(p,n,d){
  let v=0n,den=1n;for(let i=p.length-1;i>=0;i--){v=v*n+p[i]*den;den*=d}
  return v>0n?1:v<0n?-1:0;
}
function variation(seq,n,d){
  let last=0,v=0;for(const p of seq){const sig=sign(p,n,d);if(!sig)continue;if(last&&sig!==last)v++;last=sig}
  return v;
}
function realRoots(f,bits=72) {
  const seq=sturm(f),S=1n<<BigInt(bits),roots=[];
  function visit(l,h,vl,vh){
    if(vl===vh)return;
    if(h-l<=1n){roots.push({l:l.toString(),h:h.toString(),count:vl-vh});return}
    const mid=(l+h)>>1n,vm=variation(seq,mid,S);
    visit(l,mid,vl,vm);visit(mid,h,vm,vh);
  }
  visit(-2n*S,2n*S,variation(seq,-2n*S,S),variation(seq,2n*S,S));return roots;
}
module.exports={signedPrimitive,sturm,sign,variation,realRoots};
