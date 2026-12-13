function replay(){
 const S=10n**65n,T=10n**50n;
 function fac(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a}
 function parts(n,max=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(max,n);i++)for(const p of parts(n-i,i))a.push([i,...p]);return a}
 function key(a){return a.filter(x=>x>0).sort((x,y)=>y-x).join(",")}
 function mass(r,q,a){let m=fac(r)*fac(q)/fac(q-a.length),d=1n,c={};for(let x of a){d*=fac(x);c[x]=(c[x]||0)+1}for(let x of Object.values(c))d*=fac(x);if(m%d)throw Error("noninteger mass");return m/d}
 function calc(r,q,p,d,a,b,f=0,extra=[]){
 let ps=parts(r).filter(x=>x.length<=q), missing=new Set([`${r-1},1`,...extra]), rates=new Map,ms=0n;
 for(let x of ps){let h=x.filter(y=>y===1).length, v=BigInt(p)**BigInt(x.length)*BigInt(d)**BigInt(r-x.length)*BigInt(a)**BigInt(h)*BigInt(b)**BigInt(r-h);if(f)for(let y of x)v*=fac(y)**BigInt(f);rates.set(key(x),v);ms+=mass(r,q,x)}
 if(ms!==BigInt(q)**BigInt(r))throw Error("mass");
 let lo=0n,hi=0n,terms=0,active=0;
 for(let x of ps){let k=key(x);if(x.length===1||missing.has(k))continue;let rate=rates.get(k),groups=new Map,parents=new Map;
 for(let i=0;i<x.length+(x.length<q?1:0);i++){let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let pk=key(y);if(!parents.has(pk))parents.set(pk,{y,m:0});parents.get(pk).m+=i===x.length?q-x.length:1}
 for(let {y,m} of parents.values()){let children=y.map((_,j)=>key(y.map((v,i)=>v-(i===j?1:0))));if(children.some(t=>missing.has(t)))continue;let e=children.reduce((v,t)=>v+rates.get(t),0n)-rate;if(e<=0n)throw Error("bad exponent");groups.set(e,(groups.get(e)||0)+m);active+=m}
 let poly=new Map([[0n,1n]]);for(let [e,m] of groups){let z=new Map;let c=1n;for(let j=0;j<=m;j++){for(let [v,w] of poly){let e2=v+e*BigInt(j);z.set(e2,(z.get(e2)||0n)+w*c)}c=-c*BigInt(m-j)/BigInt(j+1)}poly=z}
 let l=0n,h=0n;for(let [e,c] of poly){if(!c)continue;let n=c*rate*S,den=rate+e,v=n/den,rem=n%den;l+=v-(rem<0n?1n:0n);h+=v+(rem>0n?1n:0n);terms++}let m=mass(r,q,x);lo+=m*(l<0n?0n:l);hi+=m*(h>S?S:h)}
 let den=(BigInt(q)**BigInt(r)-BigInt(q))*(S/T);return {r,q,p,d,a,b,f,extra,lo:String(lo/den),hi:String((hi+den-1n)/den),terms,active}
 }
 const prior=[[4,7,1,4,"45652755762989986559076325393865772648481681627867"],[5,7,1,4,"51416845165408076895200903516812511027693652839086"],[6,9,1,2,"54510997514923790811135368764733630514708996432399"],[7,11,1,2,"57577506790114797516563221594011663309932169008561"],[8,13,1,2,"60185888341598979162247071818134357961224355973102"],[10,17,1,2,"64439899189555442036290317532104001483764821184766"]];
 let rows=[];for(let [r,q,p,d,upper] of prior){let baseline=calc(r,q,p,d,1,1);if(baseline.hi!==upper)throw Error("baseline "+r+" "+baseline.hi);let best=baseline;let candidates=0;for(let [a,b,f] of [[1,2,0],[2,3,0],[3,4,0],[4,5,0],[5,4,0],[4,3,0],[3,2,0],[2,1,0],[1,1,1],[2,1,1],[1,2,1]]){let t=calc(r,q,p,d,a,b,f);candidates++;if(BigInt(t.lo)>BigInt(best.lo))best=t}
 for(let x of parts(r).filter(x=>x.length>1&&x.length<=q&&key(x)!==`${r-1},1`)){let t=calc(r,q,p,d,best.a,best.b,best.f,[key(x)]);candidates++;if(BigInt(t.lo)>BigInt(best.lo))best=t}
 if(BigInt(best.lo)<=BigInt(upper))throw Error("no gain "+r);
 rows.push({baseline,best,candidates,gainOverUpper:String(BigInt(best.lo)-BigInt(upper))})}
 return {scale:String(T),internalScale:String(S),rows}
}
console.log(JSON.stringify(replay(),null,2));
