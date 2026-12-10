const fs=require('fs');
function strongTailExperiment(){
const add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],sub=([a,b],[c,d])=>[a-c,b-d],con=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,K=a=>a.join(","),div=([x,y],[a,b])=>(x*a+y*b)%(a*a+b*b)===0n&&(y*a-x*b)%(a*a+b*b)===0n,assert=(v,m)=>{if(!v)throw Error(m)};
const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true},block=(start,k)=>{let a=[];for(let p=start;a.length<k;p++)if(p%4===1&&prime(p))a.push(p);return a},gauss=p=>{for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("split")};
let seed=981337;const rnd=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*m)};
let result=[],totals={configs:0,orderedPairs:0,earlyPairDifferences:0,tailProfiles:0,conditionalLabels:0,laterCleanLabels:0};
for(let [sizes,starts,H] of [[[2,2],[5,150000],2],[[3,2,2],[5,350000,800000],2],[[4,2,2,2],[5,1800000,4000000,10000000],2]]){
 const blocks=sizes.map((k,i)=>block(starts[i],k)),ps=blocks.flat().map(BigInt),gs=ps.map(p=>gauss(Number(p))),q=ps.reduce((a,p)=>a*p,1n),pmax=ps[sizes[0]-1];
 const bound=16n*BigInt(H*H)*pmax**3n;assert(ps[sizes[0]]>bound,"strong threshold");
 const offs=sizes.map((x,i)=>sizes.slice(0,i).reduce((a,b)=>a+b,0)),h=gs.map((g,i)=>gs.reduce((a,c,j)=>i===j?a:mul(a,c),[1n,0n]));
 const pools=gs.map(g=>{let a=[];for(let x=-H;x<=H;x++)for(let y=-H;y<=H;y++){let z=[BigInt(x),BigInt(y)];if(N(z)>0n&&N(z)<=BigInt(H*H)&&!div(z,g))a.push(z)}return a});
 for(let s=0;s<6;s++){
 let coeffs=pools.map(a=>a[rnd(a.length)]),reps=h.map((a,i)=>mul(a,coeffs[i])),types=[[0,[]]];
 let A=[[0n,0n]];for(let j=0;j<sizes.length;j++){let block=reps.slice(offs[j],offs[j]+sizes[j]);A=A.flatMap(a=>block.map(c=>add(a,c)))}
 let S=new Set(A.map(K));assert(S.size===A.length&&A.every(a=>!S.has(K([-a[0],-a[1]]))),"disjoint");
 let palette=new Set();for(let a of A)for(let c of A){palette.add(N(add(a,c)));totals.orderedPairs++}
 let profs=sizes.map((k,j)=>{let x=[];for(let s=0;s<k;s++)for(let t=s;t<k;t++)x.push({v:add(reps[offs[j]+s],reps[offs[j]+t]),slots:[offs[j]+s,offs[j]+t]});return x});
 const early=profs[0];for(let i=0;i<early.length;i++)for(let j=i+1;j<early.length;j++){let d=sub(early[i].v,early[j].v);assert(N(d)>0n,"early distinct");for(let k=sizes[0];k<gs.length;k++){assert(!div(d,con(gs[k])),"conjugate injectivity");totals.earlyPairDifferences++}}
 let tails=[{v:[0n,0n],slots:[]}];for(let j=1;j<profs.length;j++)tails=tails.flatMap(a=>profs[j].map(c=>({v:add(a.v,c.v),slots:[...a.slots,...c.slots]})));
 let cleanAll=new Set(),minClean=Infinity;for(let tail of tails){let labels=new Set(),clean=0,om=[...new Set(tail.slots)];for(let e of early){let L=N(add(e.v,tail.v));assert(palette.has(L),"attained");labels.add(L);totals.conditionalLabels++;if(om.every(i=>L%ps[i]!==0n)){clean++;let before=cleanAll.size;cleanAll.add(L);assert(cleanAll.size===before+1,"clean-tail disjoint");totals.laterCleanLabels++}}
 assert(labels.size===early.length,"conditional injective");assert(clean>=early.length-2*(sizes.length-1),"clean lower");minClean=Math.min(minClean,clean);totals.tailProfiles++}
 let V=early.length*tails.length,lower=(early.length-2*(sizes.length-1))*tails.length,cap=A.reduce((m,z)=>N(z)>m?N(z):m,0n);assert(palette.size>=lower&&palette.size<=V,"global lower");
 totals.configs++;result.push({blocks,H,bound:String(bound),n:A.length,K:palette.size,V,lower,cleanLabels:cleanAll.size,minClean,cap:String(cap),q:String(q),strictSubperiod:4n*cap<q,coeffs:coeffs.map(z=>z.map(String)),A:A.map(z=>z.map(String))});
 }
}
return {totals,result}
}
function liftWitness(base){
const add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],sub=([a,b],[c,d])=>[a-c,b-d],con=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,K=a=>a.join(","),div=([x,y],[a,b])=>(x*a+y*b)%(a*a+b*b)===0n&&(y*a-x*b)%(a*a+b*b)===0n,assert=(v,m)=>{if(!v)throw Error(m)},gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const gauss=p=>{for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("split")};
const G0=base.ps.map(gauss).reduce(mul,[1n,0n]),A0=base.best.coords.map(z=>z.map(BigInt)),[v,w]=base.best.normOnly[0].vectors.map(z=>z.split(",").map(BigInt)),d=sub(v,w);assert(N(v)===N(w),"witness");
 let outputs=[];for(let [p,r,sign,huge] of [[101,109,1,false],[101,109,-1,false],[101,109,-1,true],[10009,10037,1,false]]){
 let g=gauss(p),h=gauss(r);g=[g[0],BigInt(sign)*g[1]];let G1=mul(g,h),c=[1n,0n];if(huge){let a=mul(mul(g,d),con(G0)),f=gcd(a[0],a[1]);c=[-a[1]/f,a[0]/f]}assert(!div(c,g),"exact omitted new prime");
 let rep=[mul(G0,mul(h,c)),mul(G0,g)],A=A0.flatMap(a=>rep.map(z=>add(mul(G1,a),z))),S=new Set(A.map(K));assert(S.size===A.length&&A.every(a=>!S.has(K([-a[0],-a[1]]))),"lift disjoint");
 let D=new Set();for(let a of A)for(let b of A)D.add(N(add(a,b)));let rows=[];for(let i=0;i<2;i++)for(let j=i;j<2;j++){let t=add(rep[i],rep[j]),V=add(mul(G1,v),t),W=add(mul(G1,w),t),equal=N(V)===N(W),required=[...new Set([i,j])].every(k=>div(d,con(k===0?g:h)));assert(!equal||required,"lift divisibility");rows.push({i,j,equal,required,L1:String(N(V)),L2:String(N(W))})}
 let q=BigInt(base.q)*BigInt(p*r),cap=A.reduce((m,a)=>N(a)>m?N(a):m,0n);outputs.push({p,r,sign,huge,c:c.map(String),cnorm:String(N(c)),n:A.length,K:D.size,q:String(q),cap:String(cap),strictSubperiod:4n*cap<q,rows,A:A.map(z=>z.map(String))});
 }
return {baseDelta:d.map(String),deltaNorm:String(N(d)),outputs}
}
console.log(JSON.stringify({strong:strongTailExperiment(),lift:liftWitness(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))[0])},null,2));
