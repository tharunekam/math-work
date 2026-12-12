function experiment(){
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], add=([a,b],[c,d])=>[a+c,b+d], norm=([a,b])=>a*a+b*b, conj=([a,b])=>[a,-b], scale=([a,b],s)=>[a*s,b*s];
 const assert=(b,msg)=>{if(!b)throw Error(msg)}, pop=x=>{let c=0;for(;x;x>>=1)c+=x&1;return c}, product=a=>a.reduce((x,y)=>x*y,1n);
 function split(p){assert(p%4===1,"split");for(let d=2;d*d<=p;d++)assert(p%d!==0,"prime");for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("factor")}
 const cfgs=[
 {name:"full-all4",p:[5,13,101,109],h:2,w:2,minw:0,cap:4},
 {name:"full-truncated5",p:[5,13,17,1009,1013],h:3,w:1,minw:0,cap:5},
 {name:"full-slice6",p:[5,13,17,29,1009,1013],h:4,w:2,minw:2,cap:6},
 {name:"full-slice7",p:[5,13,17,29,1009,1013,1033],h:4,w:2,minw:2,cap:7},
 {name:"sparse-ball6",p:[5,13,17,29,1009,1013],h:4,w:2,minw:2,cap:1},
 {name:"sparse-ball7",p:[5,13,17,29,1009,1013,1033],h:4,w:2,minw:2,cap:2},
 {name:"sparse-separated8",p:[5,13,17,29,101,109,1009,1013],h:4,w:2,minw:1,cap:2}
 ];
 let results=[];
 for(const c of cfgs){
  const g=c.p.length,all=(1<<g)-1,ps=c.p.map(BigInt),Q=product(ps),pi=c.p.map(split),words=Array.from({length:1<<g},(_,i)=>i).filter(i=>pop(i)<=c.cap);
  const Ts=Array.from({length:1<<c.h},(_,i)=>i).filter(i=>pop(i)>=c.minw&&pop(i)<=c.w);
  const ss=Ts.map(T=>product(ps.filter((_,i)=>(T>>i)&1)));
  const zs=words.map(u=>pi.reduce((z,p,i)=>mul(z,(u>>i)&1?conj(p):p),[1n,0n]));
  const controls=Array(ss.length),used=new Set();
  for(const j of ss.map((_,j)=>j).sort((j,k)=>ss[j]<ss[k]?-1:1)){let t=ss[j];while(t>0n&&(gcd(t,Q)!==1n||used.has(t)))t--;assert(t>0n,"control radius");used.add(t);controls[j]=t}
  for(const control of [false,true]){
   const scalars=control?controls:ss,P=[];
   for(let i=0;i<Ts.length;i++)for(let j=0;j<words.length;j++)P.push({T:Ts[i],u:words[j],z:scale(zs[j],scalars[i])});
   let n=P.length,keys=new Set(P.flatMap(({z})=>[z.join(","),scale(z,-1n).join(",")]));assert(keys.size===2*n,"disjoint");
   let K=new Set(),pins=Array.from({length:n},()=>new Set()),selected=new Map(Ts.map(T=>[T,new Set()])),supportSet=new Set(),radialPairPalettes=new Map(),gcdD=0n,checks=0,selectedEdges=0,eligible=0,unequalHigher=0;
   for(const T of Ts)for(const u of words)if(words.some(v=>((u^v)&(all^T))===(all^T)))eligible++;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    let a=P[i],b=P[j],d=norm(add(a.z,b.z));assert(d>0n,"positive");let k=String(d);K.add(k);pins[i].add(k);gcdD=gcd(gcdD,d);
    let sup=0;
    for(let r=0;r<g;r++){
     let p=ps[r],s=(a.T>>r)&1,t=(b.T>>r)&1,op=((a.u^b.u)>>r)&1,hit=d%p===0n;
     if(!control){
      if(s!==t){assert(hit,"unequal radial lower valuation");if(!op)assert(d%(p*p)!==0n,"unequal radial equal orientation exact");else if(d%(p*p)===0n)unequalHigher++}
      else if(op)assert(s?d%(p*p)===0n&&d%(p*p*p)!==0n:!hit,"opposite orientation exact valuation");
      else assert(d%(p**BigInt(2*s+1))===0n,"equal orientation lower valuation");
     }
     if(hit)sup|=1<<r;checks++;
    }
    supportSet.add(sup);
    if(a.T===b.T&&((a.u^b.u)&(all^a.T))===(all^a.T)){
     if(!control)assert(sup===a.T,"selected actual support");
     selected.get(a.T).add(k);selectedEdges++;
    }
    let rkey=[Math.min(a.T,b.T),Math.max(a.T,b.T)].join(",");
    if(!radialPairPalettes.has(rkey))radialPairPalettes.set(rkey,new Set());radialPairPalettes.get(rkey).add(k);
   }
   let selUnion=new Set([...selected.values()].flatMap(x=>[...x])),sumSel=[...selected.values()].reduce((x,y)=>x+y.size,0);
   if(!control){
    assert(selUnion.size===sumSel,"disjoint selected labels");
    assert(2*sumSel>=eligible,"matched complement bound");
    if(c.cap===g){for(const [T,S] of selected){let d=2**(g-pop(T))*3**pop(T);assert(S.size===Math.ceil(d/2),"exact selected formula")}assert(2*K.size>=n,"full-angle obstruction")}
   }
   let R2=P.reduce((m,a)=>norm(a.z)>m?norm(a.z):m,0n);
   let minPin=Math.min(...pins.map(s=>s.size)),maxPin=Math.max(...pins.map(s=>s.size));
   results.push({name:c.name,control,n,rows:g,radialMasks:Ts.length,orientationMasks:words.length,scalars:scalars.map(String),Q:String(Q),radiusSquared:String(R2),subperiod:R2<Q*Q,completeEdges:n*n,primeChecks:checks,K:K.size,gcdSquaredDistances:String(gcdD),supportClasses:supportSet.size,minPin,maxPin,eligible,selectedEdges,selectedLabels:selUnion.size,selectedLayerSum:sumSel,radialPairLabelSum:[...radialPairPalettes.values()].reduce((x,y)=>x+y.size,0),selectedByMask:[...selected].map(([T,S])=>[T,S.size]),unequalHigher});
  }
 }
 return {configs:cfgs,results};
}
console.log(JSON.stringify(experiment(),null,2));
