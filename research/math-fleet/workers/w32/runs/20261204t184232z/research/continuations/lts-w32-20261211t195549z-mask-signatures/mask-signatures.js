'use strict';
function run(){
 const assert=(x,s)=>{if(!x)throw Error(s)},G=([a,b])=>[BigInt(a),BigInt(b)],M=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b,C=([a,b])=>[a,-b],P=(z,e)=>{let w=[1n,0n];while(e--)w=M(w,z);return w},pr=zs=>zs.reduce(M,[1n,0n]),sc=([a,b],k)=>[a*k,b*k],gcd=(a,b)=>b?gcd(b,a%b):a,parity=w=>{let t=0;while(w){t^=w&1;w>>=1}return t},val=(d,p)=>{let v=0;while(d%p===0n){d/=p;v++}return v},cart=ms=>ms.reduce((a,m)=>a.flatMap(w=>m.map(x=>[...w,x])),[[]]),range=n=>Array.from({length:n},(_,i)=>i),rect=(a,b)=>range(a+1).flatMap(k=>range(b+1).map(l=>[k,l])),sig=([k,l],[K,L])=>k===K&&l===L?"eq":k===K||l===L?null:[Math.min(l,L)-Math.max(k,K),Math.min(k,K)-Math.max(l,L)],key=JSON.stringify;
 const ctxs=[[[3,2],[2,1]],[[4,1],[5,2]],[[6,1],[5,4]],[[7,2],[6,5]],[[8,3],[8,5]],[[9,4],[10,1]]].map(r=>r.map(G));
 function local(M){let d=new Set(["eq"]);for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++){let s=sig(M[i],M[j]);if(s!==null)d.add(key(s))}return d.size}
 const config=[];const tri=[[0,0],[0,1],[1,1]],band=rect(3,3).filter(([k,l])=>l-k===0||l-k===1),repeat=(x,g)=>range(g).map(()=>x);
 for(let [m,g] of [[1,4],[2,2],[3,1],[3,2],[4,1]])config.push([`square-${m}-${g}`,2,m,cart(repeat(rect(m,m),g)),false]);
 for(let [a,b,g] of [[1,4,2],[2,3,2]])config.push([`rectangle-${a}-${b}-${g}`,2,Math.max(a,b),cart(repeat(rect(a,b),g)),false]);
 for(let g of [2,3,4,5])config.push([`triangle-${g}`,2,1,cart(repeat(tri,g)),false]);
 for(let g of [2,3])config.push([`diagonal-band-${g}`,2,3,cart(repeat(band,g)),false]);
 config.push(["diagonal-4",2,2,cart(repeat([[0,0],[1,1],[2,2]],4)),false],["triangle-control-4",2,1,cart(repeat(tri,4)),true],["band-control-2",2,3,cart(repeat(band,2)),true]);
 for(let [g,m,total] of [[5,2,5],[6,1,3]])config.push([`correlated-diagonal-${g}-${m}`,3,m,cart(repeat(range(m+1),g)).filter(w=>w.reduce((a,b)=>a+b,0)===total).map(w=>w.map(k=>[k,k])),false]);
 let all=[];
 for(let [name,L,m,words,control] of config){
   let g=words[0].length,ctx=ctxs.slice(0,g),used=ctx.flat().map(N).reduce((a,b)=>a*b,1n),rows=[];
   for(let b=2;rows.length<L;b+=2){let p=G([1,b]),q=G([1,-3*b]);if(gcd(N(p),N(q))!==1n||gcd(N(p)*N(q),used)!==1n)continue;rows.push([p,q]);used*=N(p)*N(q)}
   let F=rows.map(([p,q],i)=>[sc(control&&i%2===0?C(q):q,N(p)),sc(p,N(q))]),cs=words.map(w=>pr(w.map(([k,l],j)=>{let [u,v]=ctx[j];return pr([P(u,m+l),P(C(u),2*m-k),P(v,2*m-l),P(C(v),m+k)])})));
   let A=[],B=[],by=[];
   for(let w=0;w<2**L;w++){let z=pr(F.map((r,i)=>r[(w>>i)&1]));by[w]=cs.map(c=>M(z,c));for(let h=0;h<words.length;h++)(parity(w)?B:A).push([w,h,by[w][h]])}
   let n=A.length,pts=new Set([...A.map(x=>x[2].join(",")),...B.map(x=>sc(x[2],-1n).join(","))]);assert(pts.size===2*n&&B.length===n,"disjoint");
   let K=new Set(),sel=new Set(),minPin=n,gg=0n,rad=0n;
   for(let [w,h,z] of A){let pin=new Set();for(let [v,k,t] of B){let d=N([z[0]+t[0],z[1]+t[1]]);assert(d>0n,"positive");K.add(d);pin.add(d);gg=gcd(gg,d);if(h===k&&((w^v)&((w^v)-1))===0)sel.add(d)}minPin=Math.min(minPin,pin.size)}
   for(let [w,h,z] of [...A,...B])if(N(z)>rad)rad=N(z);
   let signatures=new Map();for(let h=0;h<words.length;h++)for(let k=h;k<words.length;k++){let s=words[h].map((x,j)=>sig(x,words[k][j]));if(!s.includes(null)&&!signatures.has(key(s)))signatures.set(key(s),[s,h,k])}
   let seen=new Set(),checks=0;
   for(let [s,h,k] of signatures.values())for(let w=0;w<2**L;w+=2){if(parity(w))continue;let z=by[w][h],t=by[w|1][k],d=N([z[0]+t[0],z[1]+t[1]]);
    for(let j=0;j<g;j++){let a=val(d,N(ctx[j][0]))-3*m,b=val(d,N(ctx[j][1]))-3*m;assert(s[j]==="eq"?a+b>=0:a===s[j][0]&&b===s[j][1],"valuation");checks++}
    assert(!seen.has(d),"injectivity");seen.add(d)}
   assert(seen.size===2**(L-2)*signatures.size,"witness count");
   if(!control)assert(sel.size===(2**L-1)*new Set(words.map(w=>key(w.map(([k,l])=>l-k)))).size,"selected");
   all.push({name,L,g,m,control,n,K:K.size,selected:sel.size,signatures:signatures.size,witnesses:seen.size,valuationChecks:checks,minPin,gcd:String(gg),radiusSquared:String(rad),rows:rows.map(r=>r.map(z=>z.map(Number)))});
 }
 let Pts=rect(3,3),noSingleton=0;
 for(let z=1;z<2**Pts.length;z++){let a=Pts.filter((p,i)=>z&(1<<i)),cs=new Map();for(let [k,l] of a)cs.set(l-k,(cs.get(l-k)||0)+1);let s=[...cs.values()].filter(n=>n===1).length,r=local(a);assert(r>=a.length-2*s,"singleton bound");if(s===0){noSingleton++;assert(r>=a.length,"no singleton")}}
 const expected=[[512,202419,243,16],[162,16875,75,49],[32,693,21,16],[512,122451,147,256],[50,1467,27,29],[200,28188,108,121],[288,46620,108,121],[18,252,12,4],[54,2040,24,8],[162,16368,48,16],[486,131040,96,32],[98,2300,12,64],[686,55288,24,512],[162,2499,3,81],[162,16384,64,16],[98,2304,16,64],[204,6091,7,106],[80,2251,7,32]];
 assert(key(all.map(r=>[r.n,r.K,r.selected,r.signatures]))===key(expected),"Python replay count match");
 return {completeEdges:all.reduce((a,r)=>a+r.n*r.n,0),valuationChecks:all.reduce((a,r)=>a+r.valuationChecks,0),census:{exhaustiveMasks:65535,withoutSingletons:noSingleton},results:all}
}
console.log(JSON.stringify(run(),null,2));
