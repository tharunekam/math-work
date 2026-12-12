function replay(data){
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
 const count=x=>x.toString(2).replaceAll("0","").length;
 const fact=(p)=>{for(let b=1;b<p;b++)for(let a=1;a<=b;a++)if(a*a+b*b===p)return [BigInt(a),BigInt(b)];throw Error("factor")};
 const check=(x,msg)=>{if(!x)throw Error(msg)};
 const prod=a=>a.reduce((s,x)=>s*x,1n);
 let results=[],fields=0,kernelChecks=0,valuationChecks=0;
 for(const c of data.configs){
  const g=c.p.length,ps=c.p.map(BigInt),Q=prod(ps),pi=c.p.map(fact),all=(1<<g)-1;
  let U=[],T=[];for(let i=0;i<=all;i++)if(count(i)<=c.cap)U.push(i);
  for(let i=0;i<1<<c.h;i++)if(count(i)>=c.minw&&count(i)<=c.w)T.push(i);
  const scalar=T.map(t=>prod(ps.filter((p,i)=>t&(1<<i))));
  let coprime=[],used=new Set();
  for(const s of [...scalar].sort((a,b)=>a<b?-1:1)){let x=s;for(;used.has(x)||gcd(Q,x)!==1n;x--){}used.add(x);coprime[scalar.indexOf(s)]=x}
  let Z=U.map(u=>{let x=1n,y=0n;for(let i=0;i<g;i++){let [a,b]=pi[i];if(u&(1<<i))b=-b;[x,y]=[x*a-y*b,x*b+y*a]}return [x,y]});
  for(const control of [false,true]){
   let s=control?coprime:scalar;
   const P=T.flatMap((t,i)=>U.map((u,j)=>({t,u,x:s[i]*Z[j][0],y:s[i]*Z[j][1],s:s[i]})));
   let n=P.length,labels=new Set(),pin=Array.from({length:n},()=>new Set()),selected=T.map(()=>new Set()),support=new Set(),diag=new Set(),pinDiag=new Set(),gcdD=0n,unequalHigher=0,radialPair=new Map();
   let selectedEdges=0,eligible=U.filter(u=>U.some(v=>v===u)).length;
   eligible=T.reduce((k,t)=>k+U.filter(v=>U.some(u=>((u^v)&(all^t))===(all^t))).length,0);
   for(let i=0;i<n;i++)for(let j=i;j<n;j++){
    const a=P[i],b=P[j],m=Q*(a.s*a.s+b.s*b.s)+2n*(a.x*b.x+a.y*b.y),D=a.u^b.u;
    labels.add(m);pin[i].add(m);pin[j].add(m);gcdD=gcd(gcdD,m);
    let sup=0;
    for(let k=0;k<g;k++){
     let p=ps[k],va=(a.t>>k)&1,vb=(b.t>>k)&1,op=(D>>k)&1;
     let v=0,z=m;while(z%p===0n){z/=p;v++}if(v>0)sup|=1<<k;
     if(!control){check(va===vb?(op?v===2*va:v>=2*va+1):(op?v>=1:v===1),"valuation replay");if(va!==vb&&op&&v>=2)unequalHigher+=i===j?1:2;valuationChecks+=i===j?1:2}
    }
    support.add(sup);
    if(a.t===b.t){
     diag.add(m);
     if(a.u===0||b.u===0)pinDiag.add(m);
     // Independent factorization: common factors outside D, real part of product on D.
     let x=1n,y=0n,PD=1n;for(let k=0;k<g;k++)if(D&(1<<k)){let [r,t]=pi[k];if(a.u&(1<<k))t=-t;[x,y]=[x*r-y*t,x*t+y*r];PD*=ps[k]}
     check(m===4n*(Q/PD)*(a.s*x)**2n,"squarefree factor");
     for(let k=0;k<g;k++)if(D&(1<<k))check(x%ps[k]!==0n,"real part coprime");
     kernelChecks+=i===j?1:2;
     if((D&(all^a.t))===(all^a.t)){selected[T.indexOf(a.t)].add(m);selectedEdges+=i===j?1:2}
    }
    let pair=[Math.min(a.t,b.t),Math.max(a.t,b.t)].join(",");
    if(!radialPair.has(pair))radialPair.set(pair,new Set());radialPair.get(pair).add(m);
   }
   check(pinDiag.size===n,"common pin gives linear lower bound");
   let r={name:c.name,control,n,K:labels.size,gcdSquaredDistances:String(gcdD),supportClasses:support.size,minPin:Math.min(...pin.map(x=>x.size)),maxPin:Math.max(...pin.map(x=>x.size)),eligible,selectedEdges,selectedLabels:new Set(selected.flatMap(x=>[...x])).size,selectedLayerSum:selected.reduce((k,x)=>k+x.size,0),radialPairLabelSum:[...radialPair.values()].reduce((k,x)=>k+x.size,0),selectedByMask:T.map((t,j)=>[t,selected[j].size]),unequalHigher,scalars:s.map(String)};
   let orig=data.results.find(x=>x.name===c.name&&x.control===control);
   for(let [k,v] of Object.entries(r)){check(JSON.stringify(v)===JSON.stringify(orig[k]),"mismatch "+c.name+" "+k);fields++}
   results.push({...r,completeEdges:n*n,diagonalLabels:diag.size,commonPinDiagonalLabels:pinDiag.size});
  }
 }
 return {fields,kernelChecks,valuationChecks,results};
}
function coupled(){
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
 const norm=([x,y])=>x*x+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],add=([x,y],[u,v])=>[x+u,y+v],sc=([x,y],s)=>[x*s,y*s];
 const product=a=>a.reduce((x,y)=>x*y,1n),assert=(v,m)=>{if(!v)throw Error(m)};
 const factors=p=>{for(let a=1;a*a<=p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("factor")};
 const configs=[{ps:[5,241,13,17],rad:0},{ps:[5,241,13,17,1009],rad:0},{ps:[5,241,13,17,1009,1013],rad:1},{ps:[5,241,13,17,1009,1013,1033],rad:2},{ps:[5,241,13,17,101,109,1009,1013],rad:1}];
 let rows=[];
 for(const c of configs){
  const ps=c.ps.map(BigInt),Q=product(ps),g=ps.length,pi=c.ps.map(factors),Z=[];
  for(let u=0;u<1<<g;u++)Z.push(pi.reduce((z,[a,b],i)=>mul(z,[a,(u>>i)&1?-b:b]),[1n,0n]));
  const masks=Array.from({length:1<<c.rad},(_,i)=>i),out=Array.from({length:1<<(g-2)},(_,i)=>i<<2);
  for(const control of [false,true]){
   let P=[];
   for(const v of masks){
    let R=product(ps.filter((_,i)=>i>=4&&((v>>(i-4))&1)));
    for(let t=0;t<2;t++){let s=R*(t===0?17n:13n);for(const u of out)for(const d of (t===0||control?[0,3]:[1,2]))P.push({v,t,u:u|d,z:sc(Z[u|d],s),R})}
   }
   let n=P.length,labels=new Set(),pairs=new Map(),pins=Array.from({length:n},()=>new Set()),witness=new Map(),gcdD=0n;
   assert(new Set(P.flatMap(x=>[x.z.join(","),sc(x.z,-1n).join(",")])).size===2*n,"distinct points");
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const a=P[i],b=P[j],m=norm(add(a.z,b.z));labels.add(m);pins[i].add(m);gcdD=gcd(gcdD,m);
    if(a.v===b.v&&a.t===b.t&&(a.u^b.u)===3){let k=a.v+":"+a.t;if(!witness.has(k))witness.set(k,new Set());witness.get(k).add(m);
      if(!control)assert(m===4n*(Q/(5n*241n))*(442n*a.R)**2n,"coupled selected label");
    }
    if(a.v===b.v&&a.t===b.t){let key=a.v+":"+a.t;if(!pairs.has(key))pairs.set(key,new Set());pairs.get(key).add(m)}
   }
   let overlaps=0;for(const v of masks){let a=witness.get(v+":0"),b=witness.get(v+":1");assert(a.size===1&&b.size===1,"single witness label");if([...a][0]===[...b][0])overlaps++}
   assert(overlaps===(control?0:masks.length),"cross radial overlap");
   const radius=P.reduce((k,a)=>norm(a.z)>k?norm(a.z):k,0n);
   rows.push({primes:c.ps,radialCommonMasks:masks.length,control,n,K:labels.size,completeEdges:n*n,subperiod:radius<Q*Q,radiusSquared:String(radius),Q:String(Q),gcdSquaredDistances:String(gcdD),witnessOverlaps:overlaps,selectedEdges:2*n/2,minimumPin:Math.min(...pins.map(x=>x.size)),diagonalLayerLabelSum:[...pairs.values()].reduce((k,x)=>k+x.size,0),diagonalUnion:new Set([...pairs.values()].flatMap(x=>[...x])).size});
  }
 }
 return rows;
}
const fs=require('node:fs'); const data=JSON.parse(fs.readFileSync(__dirname+'/results-js.json','utf8')); console.log(JSON.stringify({replay:replay(data),coupled:coupled()},null,2));
