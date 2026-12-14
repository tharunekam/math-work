function experiment(){
 const S=10n**65n,T=10n**50n;
 function fac(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a}
 function parts(n,max=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(max,n);i++)for(const p of parts(n-i,i))a.push([i,...p]);return a}
 function key(a){return a.filter(x=>x>0).sort((x,y)=>y-x).join(",")}
 function mass(r,q,a){let m=fac(r)*fac(q)/fac(q-a.length),d=1n,c={};for(let x of a){d*=fac(x);c[x]=(c[x]||0)+1}for(let x of Object.values(c))d*=fac(x);if(m%d)throw Error("mass");return m/d}
 function calc(r,q,p,d,a,b,extra=[],target="",t=0,D=4){
 let ps=parts(r).filter(x=>x.length<=q), missing=new Set([`${r-1},1`,...extra]), rates=new Map,ms=0n;
 for(let x of ps){let h=x.filter(y=>y===1).length;rates.set(key(x),BigInt(p)**BigInt(x.length)*BigInt(d)**BigInt(r-x.length)*BigInt(a)**BigInt(h)*BigInt(b)**BigInt(r-h));ms+=mass(r,q,x)}
 if(ms!==BigInt(q)**BigInt(r))throw Error("mass");
 let lo=0n,hi=0n,terms=0;
 for(let x of ps){let k=key(x);if(x.length===1||missing.has(k)||(k===target&&t===D))continue;let rate=rates.get(k),poly=new Map([[0n,1n]]),den=1n;
 for(let i=0;i<x.length+(x.length<q?1:0);i++){let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let children=y.map((_,j)=>key(y.map((v,l)=>v-(l===j?1:0))));if(children.some(z=>missing.has(z)))continue;
 let e=children.reduce((v,z)=>v+rates.get(z),0n)-rate;if(e<=0n)throw Error("rate");
 let m=children.filter(z=>z===target).length-(k===target?1:0);if(m<0)throw Error("m");
 let A=BigInt(D)**BigInt(m),B=BigInt(D-t)**BigInt(m);if(B===0n)continue;
 for(let l=0;l<(i===x.length?q-x.length:1);l++){let z=new Map;for(let [v,w] of poly){z.set(v,(z.get(v)||0n)+A*w);z.set(v+e,(z.get(v+e)||0n)-B*w)}poly=z;den*=A}
 }
 let l=0n,h=0n;for(let [e,c] of poly){if(!c)continue;let n=c*rate*S*BigInt(k===target?D-t:D),dd=(rate+e)*den*BigInt(D),v=n/dd,rem=n%dd;l+=v-(rem<0n?1n:0n);h+=v+(rem>0n?1n:0n);terms++}let m=mass(r,q,x);lo+=m*(l<0n?0n:l);hi+=m*(h>S?S:h)}
 let den=(BigInt(q)**BigInt(r)-BigInt(q))*(S/T);return {r,q,p,d,a,b,extra,target,t,D,lo:String(lo/den),hi:String((hi+den-1n)/den),terms}
 }
 const prior=[[4,7,1,4,1,1,["2,2"],"46013123905043956701692004788347127982270175720137"],[5,7,1,4,1,1,["3,2"],"51508752419364220241474833292153613830272945119744"],[6,9,1,2,4,5,["2,2,2"],"54793932978489242063660756983188089545052172547130"],[7,11,1,2,1,1,["3,2,2"],"57669296222064147716404214303259624922732079908716"],[8,13,1,2,1,1,["2,2,2,2"],"60213886463479454522598796324274932495182901694436"],[10,17,1,2,1,1,["2,2,2,2,2"],"64440784754335573889372651592880134250695628390814"]];
 let rows=[],convexChecks=0;for(let [r,q,p,d,a,b,extra,upper] of prior){let baseline=calc(r,q,p,d,a,b,extra);if(baseline.hi!==upper)throw Error("baseline "+r+" "+baseline.hi);let best=baseline,n=0,interiorWins=0;for(let x of parts(r).filter(x=>x.length>1&&x.length<=q&&key(x)!==`${r-1},1`&&!extra.includes(key(x)))){let target=key(x),end=calc(r,q,p,d,a,b,extra,target,4),vv=[];n++;for(let t=1;t<4;t++){let z=calc(r,q,p,d,a,b,extra,target,t);n++;vv.push(z);if(BigInt(z.lo)>BigInt(baseline.hi)&&BigInt(z.lo)>BigInt(end.hi))interiorWins++;if(x.every(v=>v%2===0)){if(4n*BigInt(z.lo)>BigInt(4-t)*BigInt(baseline.hi)+BigInt(t)*BigInt(end.hi))throw Error("convex");convexChecks++}if(BigInt(z.lo)>BigInt(best.lo))best=z}if(BigInt(end.lo)>BigInt(best.lo))best=end}
 let fractionalBest=best;
 for(let q1 of [q-1,q+1,q+2]){if(q1<2)continue;let z=calc(r,q1,p,d,a,b,extra,best.target,best.t);n++;if(BigInt(z.lo)>BigInt(best.lo))best=z}
 for(let [p1,d1] of [[1,3],[2,3],[3,4],[1,5]]){let z=calc(r,best.q,p1,d1,a,b,extra,best.target,best.t);n++;if(BigInt(z.lo)>BigInt(best.lo))best=z}
 rows.push({baseline,fractionalBest,best,n,interiorWins,gainOverUpper:String(BigInt(best.lo)-BigInt(upper))})}
 return {scale:String(T),internalScale:String(S),rows,convexChecks}
}
console.log(JSON.stringify(experiment(),null,2));
