// Run: node valuation-audit.js gcd-rich-masks.json
function valuationAudit(records){
 const abs=x=>x<0n?-x:x, norm=([x,y])=>x*x+y*y, mul=([x,y],[a,b])=>[x*a-y*b,x*b+y*a], conj=([x,y])=>[x,-y], sub=([x,y],[a,b])=>[x-a,y-b], gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 function prime(p){for(let j=2;j*j<=p;j++)if(p%j===0)return false;return p>=2}
 function factor(p){for(let y=1;y*y<p;y++)for(let x=y;x*x+y*y<=p;x++)if(x*x+y*y===p)return [BigInt(y),BigInt(x)];throw Error("no factor")}
 function valG(z,d,e){let q=norm(d),r=0;while(r<e){let a=z[0]*d[0]+z[1]*d[1],b=z[1]*d[0]-z[0]*d[1];if(a%q||b%q)break;z=[a/q,b/q];r++}return r}
 function valN(z,p,e){let r=0;while(r<e&&z%p===0n){z/=p;r++}return r}
 let valuations=0,positive=0,capped=0,nontrivialPowers=0;
 const M=[];for(let x=-3;x<=3;x++)for(let y=-3;y<=3;y++)M.push([BigInt(x),BigInt(y)]);
 for(let p of [5,13,17,29])for(let e=1;e<=5;e++){let pi=factor(p),w=[1n,0n];for(let i=0;i<e;i++)w=mul(w,pi);
 for(let a of M)for(let b of M){let q=norm(sub(mul(conj(w),a),mul(w,b))),lhs=valN(q,BigInt(p),e),rhs=Math.min(e,valG(a,pi,e)+valG(b,conj(pi),e));if(lhs!==rhs)throw Error("valuation equality");valuations++;if(lhs)positive++;if(lhs===e)capped++;if(e>1&&lhs>1)nontrivialPowers++}
 }
 const reviewed=[];
 for(let t of records){let {k,r,starts}=t;let groups=Array.from({length:k},()=>[1n,0n]),alloc=[],P=1n;
 for(let lo of starts){let j=0;for(let p=lo;p<2*lo;p++)if(p%4===1&&prime(p)){let i=j++%k;groups[i]=mul(groups[i],factor(p));alloc.push({i,p,lo});P*=BigInt(p)}}
 let wa=groups.map((_,i)=>groups.filter((_,j)=>i!==j).reduce(mul,[1n,0n]));
 let A=[],B=[];for(let i=0;i<k;i++)for(let j=0;j<r;j++){let ni=norm(groups[i]);let [x,y]=mul(conj(wa[i]),[BigInt(j+1),BigInt(j%2)]),[u,v]=mul(wa[i],[BigInt(j+1),BigInt((j+1)%3)]);A.push([ni*x,ni*y]);B.push([ni*u,ni*v]);}
 if(new Set(A.map(String)).size!==k*r||new Set(B.map(String)).size!==k*r||A.some(a=>B.some(b=>String(a)===String(b))))throw Error("overlap");
 let ds=A.map(([x,y])=>B.map(([a,b])=>(x-a)*(x-a)+(y-b)*(y-b))),flat=ds.flat(),g=flat.reduce(gcd),K=new Set(flat.map(String)).size,seen=new Set(),checks=0;
 for(let {i,p,lo} of alloc){let pp=BigInt(p);for(let a=0;a<A.length;a++)for(let b=0;b<B.length;b++){let ai=Math.floor(a/r)===i,bi=Math.floor(b/r)===i;if((ds[a][b]%pp===0n)!==(ai||bi))throw Error("prime graph");if(ai&&bi&&ds[a][b]%(pp*pp)!==0n)throw Error("square graph");if(ai||bi)seen.add([lo,a,b].join(","));checks++}}
 let H=[...A,...B].flat().map(abs).reduce((a,b)=>a>b?a:b),power=0;while(H*10n<P){H*=10n;power++}
 if(K!==t.actualK||String(g)!==t.gcd||checks!==t.pairPrimeTests||seen.size!==t.pairBlocks||power!==t.relativeHeightPower)throw Error("rich masks discrepancy");
 reviewed.push({n:t.n,K,gcd:String(g),power,pairs:flat.length,checks,pairBlocks:seen.size});
 }
 return {valuations,positive,capped,nontrivialPowers,reviewed};
}
console.log(JSON.stringify(valuationAudit(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
