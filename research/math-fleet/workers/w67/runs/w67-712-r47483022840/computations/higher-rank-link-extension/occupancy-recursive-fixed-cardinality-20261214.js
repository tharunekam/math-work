function experiment(){
 const S=10n**65n,T=10n**50n;
 function fac(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a}
 function parts(n,max=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(max,n);i++)for(const p of parts(n-i,i))a.push([i,...p]);return a}
 function key(a){return a.filter(x=>x>0).sort((x,y)=>y-x).join(",")}
 function count(q,x){let d=1n,c={};for(let v of x)c[v]=(c[v]||0)+1;for(let v of Object.values(c))d*=fac(v);return fac(q)/fac(q-x.length)/d}
 function mass(r,q,x){return count(q,x)*fac(r)/x.reduce((z,v)=>z*fac(v),1n)}
 function calculate(r,q,p,d,a,b,extra,target,t,D,priorUpper){
 let ps=parts(r).filter(x=>x.length<=q),missing=new Set([`${r-1},1`,...extra]),rates=new Map,N=Number(count(q,target.split(",").map(Number))),terms=[];
 for(let x of ps){let h=x.filter(y=>y===1).length;rates.set(key(x),BigInt(p)**BigInt(x.length)*BigInt(d)**BigInt(r-x.length)*BigInt(a)**BigInt(h)*BigInt(b)**BigInt(r-h))}
 for(let x of ps){let k=key(x);if(x.length===1||missing.has(k))continue;
 let rate=rates.get(k),poly=new Map([["0,"+(k===target?1:0),1n]]);
 for(let i=0;i<x.length+(x.length<q?1:0);i++){let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let children=y.map((_,j)=>key(y.map((v,l)=>v-(l===j?1:0))));if(children.some(z=>missing.has(z)))continue;
 let e=children.reduce((v,z)=>v+rates.get(z),0n)-rate,m=children.filter(z=>z===target).length-(k===target?1:0);if(e<=0n||m<0)throw Error("competitors");
 for(let l=0;l<(i===x.length?q-x.length:1);l++){let z=new Map(poly);for(let [v,w] of poly){let [E,L]=v.split(",");let kk=(BigInt(E)+e)+","+(Number(L)+m);z.set(kk,(z.get(kk)||0n)-w)}poly=z}
 }
 for(let [v,c] of poly){if(!c)continue;let [E,L]=v.split(",");if(Number(L)>N)throw Error("disjointness");terms.push([c*rate*mass(r,q,x),rate+BigInt(E),Number(L)])}
 }
 const den=(BigInt(q)**BigInt(r)-BigInt(q))*(S/T);
 function evaluate(probs){let lo=0n,hi=0n;for(let [c,e,L] of terms){let [n,d]=probs[L],num=c*S*n,div=e*d,v=num/div,rem=num%div;lo+=v-(rem<0n?1n:0n);hi+=v+(rem>0n?1n:0n)}return {lo:String(lo/den),hi:String((hi+den-1n)/den)}}
 let maxL=Math.max(...terms.map(x=>x[2])),ind=evaluate(Array.from({length:maxL+1},(_,L)=>[BigInt(D-t)**BigInt(L),BigInt(D)**BigInt(L)]));if(ind.hi!==priorUpper)throw Error("independent mismatch "+r+" "+ind.hi);
 let best=null,strict=0,rows=[];
 for(let m=0;m<=N;m++){let probs=[[1n,1n]];for(let L=1;L<=maxL;L++){let [v,w]=probs[L-1];probs.push([v*BigInt(Math.max(0,N-m-L+1)),w*BigInt(N-L+1)])}let z={m,...evaluate(probs)};if(BigInt(z.lo)>BigInt(ind.hi))strict++;if(!best||BigInt(z.lo)>BigInt(best.lo))best=z;rows.push(z)}
 if(BigInt(best.lo)<=BigInt(ind.hi))throw Error("no strict gain");
 let unique=rows.filter(z=>z.m!==best.m).every(z=>BigInt(z.hi)<BigInt(best.lo));if(!unique)throw Error("uniqueness");
 return {r,q,p,d,a,b,extra,target,N,terms:terms.length,maxL,ind,best,strict,unique,endpoints:[rows[0],rows[N]],gain:String(BigInt(best.lo)-BigInt(ind.hi))}
 }
 return {scale:String(T),internalScale:String(S),rows:[
 calculate(5,6,1,5,1,1,["3,2"],"1,1,1,1,1",1,4,"52596603764421598786586548991206770983588827761379"),
 calculate(6,8,1,2,4,5,["2,2,2"],"1,1,1,1,1,1",1,4,"55394808254851599900320858685897926228422513301520"),
 calculate(7,10,1,2,1,1,["3,2,2"],"4,2,1",1,4,"57881882153706834461980466878976542243178709328176")
 ]}
}
console.log(JSON.stringify(experiment(),null,2));
