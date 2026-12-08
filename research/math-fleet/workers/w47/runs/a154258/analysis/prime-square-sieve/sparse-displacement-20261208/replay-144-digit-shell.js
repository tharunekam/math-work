"use strict";
function auditThird(root,axes,individual,hash){
 const m=BigInt(root.m),M=m*m,F=1n<<BigInt(root.a),k=BigInt(root.k),cap=2n*m;
 let pow=BigInt(root.w),e=(m-1n)/2n,v=1n;while(e){if(e&1n)v=v*pow%m;pow=pow*pow%m;e>>=1n;}
 if(m!==F*k+1n||!(k&1n)||k<=0n||k>=F||v!==m-1n)throw Error("Proth");
 const fib=[0n,1n];while(fib.at(-1)<=M)fib.push(fib.at(-1)+fib.at(-2));
 const known=new Map(),by=new Map(),ind=new Map(),palette=[],idx=new Map(),counts=[];
 function id(p){if(!idx.has(p)){idx.set(p,palette.length);palette.push(p);counts.push(0);}return idx.get(p);}
 for(const a of axes)if(a.hit){const key=a.coordinate+"-"+a.idx;if(known.has(key))throw Error("duplicate axis");known.set(key,a);}
 for(const a of individual){if(ind.has(a.u))throw Error("duplicate automatic fallback");ind.set(a.u,a);}
 let inputs=0,eligible=0,axisCovered=0,individualCovered=0;
 for(let j=2;fib[j]*fib[j]+1n<=cap;j++){const ss=fib[j]**2n,ja=known.get("squared-"+j);for(let i=2;i<fib.length;i++){
   const u=fib[i]+ss;if(u>cap)break;if(!((fib[i]|fib[j])&1n))continue;eligible++;
   const ia=known.get("ordinary-"+i),a=ja||ia;if(!by.has(u)||by.get(u).rank<(ja?2:ia?1:0))
    by.set(u,{rank:ja?2:ia?1:0,i,j,s:ja?i:ia?ia.hit.alternative:0,t:ja?ja.hit.alternative:j,p:a?a.hit.p:null});
 }}
 const sorted=[...by.keys()].sort((a,b)=>a<b?-1:a>b?1:0);
 for(const u of sorted){let a=by.get(u),{i,j}=a;if(!a.rank){const w=ind.get(String(u));if(!w||w.i!==i||w.j!==j)throw Error("unknown exception");a=w;individualCovered++;}else axisCovered++;
   const p=BigInt(a.p),n=M+u;let {s,t}=a;
   if(Math.min(i,j,s,t)<2||p<3n||p===M||!(p&1n)||p+fib[s]+fib[t]**2n!==n||M+fib[i]+fib[j]**2n!==n||n<=450n||n>=(m+1n)**2n||!((fib[i]|fib[j])&1n)||!((fib[s]|fib[t])&1n))throw Error("original arithmetic");
   const index=id(a.p);counts[index]++;inputs++;hash.update([String(u),i,j,s,t,index].join(",")+"\n");
 }
 if(individualCovered!==individual.length||inputs!==by.size||inputs!==211139||eligible!==211599||palette.length!==5541)throw Error("original shell mismatch");
 return {root,domain:inputs,indices:eligible,axis_covered:axisCovered,individual_covered:individualCovered,candidates:palette.length,palette,counts,ordered_witness_sha256:hash.digest()};
}
if(typeof module!=="undefined")module.exports={auditThird};
