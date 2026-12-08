"use strict";
// Exact GF(2) polar-row rank. No random seed or external dependencies.
const C2=n=>n*(n-1)/2, C3=n=>n*(n-1)*(n-2)/6;
const pairs=n=>Array.from({length:n},(_,i)=>Array.from({length:n-i-1},(_,j)=>[i,i+j+1])).flat();
const triples=n=>pairs(n).flatMap(([i,j])=>Array.from({length:n-j-1},(_,k)=>[i,j,j+k+1]));
const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
function rank(rows) {
  const piv=new Map();
  for(let x of rows) while(x){
    const i=x.toString(2).length-1;
    if(piv.has(i))x^=piv.get(i);else{piv.set(i,x);break}
  }
  return piv.size;
}
function space(r){
  const edges=pairs(r), pol=pairs(edges.length), idx=new Map(edges.map((p,i)=>[p.join(),i]));
  const wedge=(a,b)=>edges.reduce((z,[i,j],k)=>z|(BigInt(((a>>i&1)*(b>>j&1))^((a>>j&1)*(b>>i&1)))<<BigInt(k)),0n);
  // Compute each polar coordinate directly from the three face wedges.
  const t=(a,b,c)=>{
    const p=wedge(a,b),q=wedge(a,c),s=wedge(b,c);
    let z=0n;
    const bit=(v,i)=>Number(v>>BigInt(i)&1n);
    for(let k=0;k<pol.length;k++){
      let [i,j]=pol[k], v=bit(p,i)*bit(q,j)^bit(p,j)*bit(q,i)^bit(p,i)*bit(s,j)^bit(p,j)*bit(s,i)^bit(q,i)*bit(s,j)^bit(q,j)*bit(s,i);
      if(v)z|=1n<<BigInt(k);
    }
    return z;
  };
  const pi=new Map(pol.map((p,i)=>[p.join(),i]));
  const coeff=(a,b,c,d)=>{
    let i=idx.get([Math.min(a,b),Math.max(a,b)].join()), j=idx.get([Math.min(c,d),Math.max(c,d)].join());
    if(i===j)return 0n;
    return 1n<<BigInt(pi.get([Math.min(i,j),Math.max(i,j)].join()));
  };
  const basis=triples(r).map(([i,j,k])=>t(1<<i,1<<j,1<<k));
  return {edges,t,coeff,basis};
}
function main(){
  const counts={dimensions:0,extraVertices:0,rankChecks:0,formulaRows:0,relationChecks:0,twoExtraCases:0,twoExtraFullRankChecks:0,twoExtraCylinderCases:0,twoExtraOtherCases:0};
  for(let r=2;r<=8;r++){
    const {edges,t,coeff,basis}=space(r);
    if(rank(basis)!==C3(r))throw Error("simplex rank");
    const ex=[];counts.dimensions++;
    for(let x=1;x<1<<r;x++){
      if(pop(x)<2)continue;
      const S=Array.from({length:r},(_,i)=>i).filter(i=>x>>i&1);
      const rows=edges.map(([i,j])=>t(1<<i,1<<j,x));
      if(rank([...basis,...rows])!==C3(r)+C2(r)-1)throw Error("single extra rank");
      counts.extraVertices++;counts.rankChecks++;
      let sum=0n, sumBase=0n;
      for(let k=0;k<edges.length;k++){
        const [i,j]=edges[k], T=S.filter(a=>a!==i&&a!==j);
        let formula=0n;
        for(const a of T){
          if(!(x>>i&1))formula^=coeff(i,j,i,a);
          if(!(x>>j&1))formula^=coeff(i,j,j,a);
        }
        for(const a of T)for(const b of T)formula^=coeff(i,a,j,b);
        if(formula!==rows[k])throw Error("raw formula");
        counts.formulaRows++;
        if((x>>i&1)&&(x>>j&1))sum^=rows[k];
      }
      for(const [i,j,k] of triples(r))if((x>>i&1)&&(x>>j&1)&&(x>>k&1))sumBase^=t(1<<i,1<<j,1<<k);
      if(sum!==sumBase)throw Error("exact relation");
      counts.relationChecks++;
      ex.push({x,rows});
    }
    // Two-extra experiments are evidence for a conjecture only, not an asserted proof.
    if(r<=6)for(let i=0;i<ex.length;i++)for(let j=i+1;j<ex.length;j++){
      let {x,rows:X}=ex[i],{x:y,rows:Y}=ex[j];
      const extra=Array.from({length:r},(_,k)=>t(1<<k,x,y));
      const L=pop(x)+1+((pop(x)+1)%2), M=pop(y)+1+((pop(y)+1)%2);
      const N=pop(x^y)+2+(pop(x^y)%2);
      const cylinder=L===4&&M===4&&N===4;
      const a=rank([...basis,...X,...Y]), b=rank([...basis,...X,...Y,...extra]);
      if(a!==b||b!==C3(r)+2*C2(r)-(cylinder?4:3))throw Error("two extra conjecture mismatch");
      counts.twoExtraCases++;counts.twoExtraFullRankChecks++;
      if(cylinder)counts.twoExtraCylinderCases++;else counts.twoExtraOtherCases++;
    }
  }
  return counts;
}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports=main;
