"use strict";
function makePairRing(C,S){
 const D=S[0]*S[1],f=[0n,1n];
 for(let i=2;i<6*D+6;i++)f.push((f[i-2]+f[i-1])%C);
 const A=[];for(let a=0;a<D;a++)A.push(f[6*a+2],f[6*a+4]);
 return {D,A,f};
}
function gcdPair(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function sumDifferenceProduct(C,A,delta){
 let pr=1n;
 for(const a of A){
  const t=a+delta;let row=1n;
  for(let i=0;i<A.length;i++){
   row*=t-A[i];
   if((i&7)===7||i+1===A.length){pr=pr*(row%C)%C;row=1n;}
  }
 }
 return (pr+C)%C;
}
function canSeparate(C,A,delta){const keys=new Set(A);for(const a of A)if(keys.has((delta+a+C)%C))return false;return true;}
function screenPair(C,S,phase,left,right){
 const {D,A,f}=makePairRing(C,S);
 if(phase<0||phase>=6||left<0||left>=right||right>=D)throw Error("indices");
 const u=f[6*left+phase],v=f[6*right+phase],delta=((u*u-v*v)%C+C)%C;
 if(!canSeparate(C,A,delta))return {phase,left,right,identical_residue:true};
 const p=sumDifferenceProduct(C,A,delta),g=gcdPair(C,p);
 return {phase,left,right,identical_residue:false,ordered_pairs:A.length*A.length,
  residue:String(p),gcd:String(g)};
}
"use strict";
function polynomialEngine(modulus) {
  const n=modulus,bits=n.toString(2).length;
  const norm=x=>{x%=n;return x<0n?x+n:x;};
  function multiply(a,b,limit=a.length+b.length-1) {
    if(!a.length||!b.length||limit<=0)return [];
    const al=Math.min(a.length,limit),bl=Math.min(b.length,limit),length=Math.min(limit,al+bl-1);
    if(al*bl<=1024){
      const t=Array(length).fill(0n);
      for(let i=0;i<al;i++)for(let j=0;j<bl&&i+j<length;j++)t[i+j]+=a[i]*b[j];
      return t.map(norm);
    }
    const width=Math.ceil((2*bits+Math.ceil(Math.log2(Math.min(al,bl)))+1)/4);
    function encode(f,l){const chunks=new Array(l);for(let i=0;i<l;i++)chunks[l-i-1]=f[i].toString(16).padStart(width,"0");return BigInt("0x"+chunks.join(""));}
    const product=(encode(a,al)*encode(b,bl)).toString(16),out=new Array(length);
    for(let i=0;i<length;i++){const end=product.length-i*width;out[i]=end<=0?0n:BigInt("0x"+product.slice(Math.max(0,end-width),end))%n;}
    return out;
  }
  function inverseSeries(f,k){
    if(f[0]!==1n)throw Error("inverse needs unit leading term");let g=[1n];
    while(g.length<k){const s=Math.min(k,2*g.length),fg=multiply(f,g,s);while(fg.length<s)fg.push(0n);
      const delta=fg.map((x,i)=>norm((i===0?2n:0n)-x));g=multiply(g,delta,s);while(g.length<s)g.push(0n);
    }
    return g;
  }
  function makeTree(xs,start=0,end=xs.length) {
    const count=end-start;
    if(count<=16){let p=[1n];for(let i=start;i<end;i++)p=multiply(p,[norm(-xs[i]),1n]);return {p,start,end};}
    const mid=start+Math.floor(count/2),a=makeTree(xs,start,mid),b=makeTree(xs,mid,end);
    return {p:multiply(a.p,b.p),a,b,start,end};
  }
  function remainder(f,tree){
    const p=tree.p,d=p.length-1;if(f.length<=d)return f;
    if(d<=32){const t=f.slice();for(let i=t.length-1;i>=d;i--){const x=norm(t[i]);for(let j=0;j<d;j++)t[i-d+j]-=x*p[j];}return t.slice(0,d).map(norm);}
    const k=f.length-d;
    if(!tree.inv||tree.inv.length<k)tree.inv=inverseSeries(p.slice().reverse(),k);
    const q=multiply(f.slice(d).reverse(),tree.inv,k).reverse(),b=multiply(q,p,d);
    return Array.from({length:d},(_,i)=>norm(f[i]-(b[i]||0n)));
  }
  function leafProduct(f,xs,tree){
    let v=1n;for(let i=tree.start;i<tree.end;i++){let z=0n;for(let j=f.length-1;j>=0;j--)z=(z*xs[i]+f[j])%n;v=v*z%n;}return v;
  }
  function valueProduct(f,xs,tree){
    const u=remainder(f,tree);
    if(!tree.a)return leafProduct(u,xs,tree);
    return valueProduct(u,xs,tree.a)*valueProduct(u,xs,tree.b)%n;
  }
  function discriminant(xs){
    const tree=makeTree(xs),der=tree.p.slice(1).map((v,i)=>v*BigInt(i+1)%n);
    let val=valueProduct(der,xs,tree);if((xs.length%4===2||xs.length%4===3)&&val)val=n-val;
    return val;
  }
  return {multiply,makeTree,remainder,valueProduct,discriminant};
}
function checkDiscriminant(C,raw){
 const xs=raw.map(x=>(x%C+C)%C),seen=new Set(xs);
 if(xs.length!==seen.size)return {distinct:false,unique:seen.size,positions:xs.length};
 const e=polynomialEngine(C),val=e.discriminant(xs),g=gcdPair(C,val);
 return {distinct:true,unique:xs.length,positions:xs.length,squared_difference_product:String(val),gcd:String(g)};
}
function checkBlock(C,S,phase,bs){
 const {A,f,D}=makePairRing(C,S);
 if(new Set(bs).size!==bs.length||bs.some(t=>t<0||t>=D))throw Error("t partition");
 const raw=[];for(const b of bs){const sq=f[6*b+phase]**2n%C;for(const a of A)raw.push((a+sq)%C);}
 return {phase,squared_digits:bs,...checkDiscriminant(C,raw)};
}
module.exports={polynomialEngine,checkDiscriminant,checkBlock};
