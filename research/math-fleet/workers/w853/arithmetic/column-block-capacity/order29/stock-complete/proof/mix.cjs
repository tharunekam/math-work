'use strict';
function makeCut(reference,logBounds,basePermanent){
 const P=BigInt(reference.permanent),n=reference.n,W=reference.weights.map(BigInt);
 if(W.length!==n||W[0]!==0n||W.some(x=>x<0n)||W.reduce((a,b)=>a+b,0n)!==BigInt(n)*P)throw Error('bad occupancies');
 const order=Array.from({length:n-1},(_,i)=>i+1).sort((d,e)=>W[d]>W[e]?-1:W[e]>W[d]?1:d-e);
 const b=Array.from({length:n},(_,d)=>d<reference.inner.length?reference.inner[d]:d);
 const price=b.map((v,d)=>v?b.map((_,j)=>j?W[d]*logBounds(BigInt(j),BigInt(v))[0]:0n):[]);
 const constant=P*logBounds(P,BigInt(basePermanent))[0];
 return function(placed){const vals=new Set(placed.filter(Boolean)),left=[];for(let d=1;d<n;d++)if(!vals.has(d))left.push(d);
 let i=0,value=constant;for(const d of order)value+=price[d][placed[d]||left[i++]];
 return value>0n?String(value*1000000000000n/(P*(1n<<70n))):null;};
}
function mixed(p,api,ref,P) {
 const extra=p.cuts.filter(x=>x.gibbs!==undefined),plain=p.cuts.filter(x=>x.gibbs===undefined);
 const base=api.check({...p,cuts:plain,open:p.open.concat(extra.map(x=>x.prefix))});
 const cut=makeCut(ref,api.get('./tangent').logBounds,P);let add=0n,least=null;
 for(const x of extra){const placed=Array(p.n).fill(0);x.prefix.forEach((d,i)=>{placed[d]=i+1;});
  const value=cut(placed);if(value===null||x.gibbs!==value)throw Error('unverified exact-reference leaf');
  const v=BigInt(value);least=least===null||v<least?v:least;let fac=1n;for(let i=2;i<=p.n-1-x.prefix.length;i++)fac*=BigInt(i);add+=fac;}
 return {...base,strict:String(BigInt(base.strict)+add),open:String(BigInt(base.open)-add),exactReferenceLeaves:extra.length,exactReferenceStrict:String(add),leastExactReferenceLowerTrillionths:least===null?null:String(least)};
}
module.exports={makeCut,mixed};