function normalizedBound(p,q,k) {
  p=BigInt(p);q=BigInt(q);let num=1n,den=1n,nodes=0,maxDepth=0;
  const pp=[1n],qq=[1n];
  function powers(d){while(pp.length<=d){pp.push(pp.at(-1)*p);qq.push(qq.at(-1)*q);}}
  function visit(n,d,left) {
    nodes++;maxDepth=Math.max(maxDepth,d);const abs=n<0n?-n:n;
    if(abs*den<num*2n*pp[d]){num=abs;den=2n*pp[d];}
    if(!left)return;
    let lift=n;
    for(let j=d;;j++) {
      powers(j);
      if(2n*BigInt(left)*qq[j] <= (lift<0n?-lift:lift))break;
      for(const sign of [-1n,1n]){const v=lift+sign*qq[j];if(v!==0n)visit(v,j,left-1);}
      lift*=p;
    }
  }
  visit(1n,0,k-1);
  function gcd(a,b){return b?gcd(b,a%b):a;}
  const g=gcd(num,den);return {p:Number(p),q:Number(q),terms:k,numerator:String(num/g),denominator:String(den/g),nodes,maxGap:maxDepth};
}
function exactTail(p,q) {
  const certificate=normalizedBound(p,q,6), P=BigInt(p),Q=BigInt(q);
  const lo=BigInt(certificate.numerator),hi=BigInt(certificate.denominator);
  let a=1n,b=1n,cutoff=0;while(lo*a<=3n*hi*b){a*=P;b*=Q;cutoff++;}
  const vals=[];a=1n;b=1n;
  for(let n=0;n<cutoff;n++){vals.push(a/b);a*=P;b*=Q;}
  const sums=new Map(),seen=new Set();let first=0,collision=null;
  for(let m=cutoff-1;m>=0;m--){
    const x=vals[m];if(seen.has(x))continue;
    const old=[...seen];seen.add(x);
    const all=[x,...old];
    outer:for(let i=0;i<all.length;i++)for(let j=i;j<all.length;j++){
      const y=all[i],z=all[j],v=x+y+z;
      if(sums.has(v)){collision={first:m,triples:[sums.get(v),[x,y,z].map(String)],sum:String(v)};break outer;}
      sums.set(v,[x,y,z].map(String));
    }
    if(collision){first=m+1;break;}
  }
  return {base:p+'/'+q,cutoff,first,collision,certificate};
}

const cases=[[4,3],[5,2],[5,3],[5,4],[7,3],[7,4],[7,5],[7,6],[8,3],[8,5],[8,7],[9,5]];
console.log(JSON.stringify(cases.map(([p,q])=>exactTail(p,q)),null,2));
