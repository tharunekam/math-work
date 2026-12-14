function experiment(){
 const mod=(x,p)=>((x%p)+p)%p, gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a), N=(x,y)=>x*x-x*y+y*y, d=(a,b)=>N(a.x-b.x,a.y-b.y);
 const mul=([a,b],[x,y])=>[a*x-b*y,a*y+b*x-b*y], inv=(a,p)=>{let t=0,u=1,b=p;while(a){let q=Math.floor(b/a);[b,a]=[a,b-q*a];[t,u]=[u,t-q*u]}if(b!==1)throw Error("inv");return mod(t,p)};
 let seed=19261214;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const cases=[], totals={replayed_edges:0,pair_incidences:0,pair_classes:0,strict_fixed:0,strict_flexible:0,primitive:0,all_active:0};
 function universe(ps,tags,offsets,cap){const P=ps.reduce((a,b)=>a*b,1),rs=ps.map(p=>Array.from({length:p},(_,i)=>i).find(r=>mod(r*r+r+1,p)===0));let g=[1,0];
  ps.forEach((p,i)=>{let z;for(let x=-Math.ceil(2*Math.sqrt(p));x<=2*Math.sqrt(p)&&!z;x++)for(let y=-Math.ceil(2*Math.sqrt(p));y<=2*Math.sqrt(p);y++)if(N(x,y)===p&&mod(x+rs[i]*y,p)===0){z=[x,y];break}if(!z)throw Error("generator");g=mul(g,z)});
  if(N(...g)!==P)throw Error("norm");
  const [a,b]=g;
  const cells=tags.map(tag=>{let h=0;ps.forEach((p,i)=>{let z=(tag>>i&1)?offsets[i]:0;h=mod(h+z*(P/p)*inv(mod(P/p,p),p),P)});
   let I=Math.round(-(a-b)*h/P),J=Math.round(b*h/P);let [dx,dy]=mul(g,[I,J]);let all=[];
   for(let i=-10;i<=10;i++)for(let j=-10;j<=10;j++){let [x,y]=mul(g,[i,j]);let pt={x:x+dx+h,y:y+dy,tag};if(!ps.every((p,k)=>mod(pt.x+rs[k]*pt.y,p)===((tag>>k&1)?offsets[k]:0)))throw Error("CRT");all.push(pt)}
   all.sort((a,b)=>N(a.x,a.y)-N(b.x,b.y)||a.x-b.x||a.y-b.y);return all.slice(0,cap)});
  return {P,rs,cells};
 }
 function palette(A,B){let H=new Map;for(let a of A)for(let b of B){let l=d(a,b);if(!l)throw Error("overlap");H.set(l,(H.get(l)||0)+1)}return H}
 function optimize(A,B,UA,UB,steps,flex){A=A.slice();B=B.slice();let H=palette(A,B);
   function adjust(x,opp,sign){for(let y of opp){let l=d(x,y),v=(H.get(l)||0)+sign;if(v)H.set(l,v);else H.delete(l)}}
   for(let step=0;step<steps;step++){let side=rand(2),X=side?B:A,Y=side?A:B,U=side?UB:UA,i=rand(X.length),old=X[i],cell=flex?U[rand(U.length)]:U.find(z=>z[0].tag===old.tag),p=cell[rand(cell.length)];if(X.includes(p))continue;if(flex&&X.filter(z=>z.tag===old.tag).length<=1&&p.tag!==old.tag)continue;
     let before=H.size;adjust(old,Y,-1);adjust(p,Y,1);if(H.size<before||H.size===before&&rand(4)===0)X[i]=p;else{adjust(p,Y,-1);adjust(old,Y,1)}}
   if(H.size!==palette(A,B).size)throw Error("incremental");return [A,B];
 }
 function audit(A,B,ps,rs,P,offsets){let H=palette(A,B),L=[...H.keys()].sort((a,b)=>a-b),alt=new Set,active=ps.map(()=>0);
   for(let a of A)for(let b of B){let x=BigInt(a.x-b.x),y=BigInt(a.y-b.y),l=((2n*x-y)**2n+3n*y*y)/4n;alt.add(Number(l));ps.forEach((p,i)=>{if(l%BigInt(p)===0n)active[i]++});let match=ps.some((p,i)=>(a.tag>>i&1)===(b.tag>>i&1));if(!match||!ps.some(p=>l%BigInt(p)===0n))throw Error("coverage")}
   if(JSON.stringify([...alt].sort((a,b)=>a-b))!==JSON.stringify(L))throw Error("replay");totals.replayed_edges+=A.length*B.length;
   let cap=0,actualPairClasses=0,certs=[];
   for(let ta of new Set(A.map(a=>a.tag)))for(let tb of new Set(B.map(b=>b.tag))){
     let U=A.filter(a=>a.tag===ta),V=B.filter(b=>b.tag===tb),idx=ps.map((p,i)=>i).filter(i=>(ta>>i&1)!==(tb>>i&1)),Q=idx.reduce((q,i)=>q*ps[i],1);
     function residue(a){let z=0;for(let i of idx){let p=ps[i],v=mod(a.x+(-1-rs[i])*a.y,p);z=mod(z+v*(Q/p)*inv(mod(Q/p,p),p),Q)}return z}
     let pairs=new Map;for(let a of U)for(let a2 of U){let w=mod(residue(a)-residue(a2),Q);if(w&&!pairs.has(w))pairs.set(w,[a,a2])}
     let used=new Set,classes=new Set;for(let [w,[a,a2]] of pairs){let Pairs=new Map,cls=null;for(let b of V){let l=d(a,b),k=d(a2,b),r=mod(k-l,Q),key=l+","+k;if(cls===null)cls=r;else if(cls!==r)throw Error("difference varies");if(r===0)throw Error("nonzero");Pairs.set(key,(Pairs.get(key)||0)+1);totals.pair_incidences++}
      if([...Pairs.values()].some(n=>n>2)||Pairs.size<Math.ceil(V.length/2)||classes.has(cls))throw Error("pair theorem");classes.add(cls);for(let key of Pairs.keys()){if(used.has(key))throw Error("overlap classes");used.add(key)}}
     let lower=pairs.size*Math.ceil(V.length/2);if(lower>L.length*(L.length-1))throw Error("capacity");cap=Math.max(cap,lower);actualPairClasses+=pairs.size;certs.push({ta,tb,Q,pins:U.length,targets:V.length,distinct_v:new Set(U.map(residue)).size,difference_classes:pairs.size,ordered_pair_lower:lower,actual_pairs:used.size});
   }
   totals.pair_classes+=actualPairClasses;let radius2=Math.max(...A.concat(B).map(a=>N(a.x,a.y))),primitive=L.reduce(gcd,0);
   return {A,B,K:L.length,labels:L,radius2,primitive,active,subperiod:radius2<P*P,pair_lower:Math.ceil((1+Math.sqrt(1+4*cap))/2),certs};
 }
 const pools=[[7,13,61],[7,19,97],[7,13,19,61,97],[7,13,31,103,199]];
 for(let ps of pools){let tags=ps.length===3?[[0,3],[5,6]]:[[0,3,12,17],[5,10,18,24]];for(let quota of [4,8,16]){let offsets=ps.map((p,i)=>1+((i+quota)%3)),u=universe(ps,tags.flat(),offsets,Math.max(40,quota*3)),UA=u.cells.slice(0,tags[0].length),UB=u.cells.slice(tags[0].length);let A=UA.flatMap(c=>c.slice(0,quota)),B=UB.flatMap(c=>c.slice(0,quota));let start=audit(A,B,ps,u.rs,u.P,offsets);let [C,D]=optimize(A,B,UA,UB,2500,false),fixed=audit(C,D,ps,u.rs,u.P,offsets);let [E,F]=optimize(C,D,UA,UB,2500,true),flexible=audit(E,F,ps,u.rs,u.P,offsets);
   let n=A.length,grid=Array.from({length:2*n},(_,i)=>({x:i%Math.ceil(Math.sqrt(2*n)),y:Math.floor(i/Math.ceil(Math.sqrt(2*n)))})),control=palette(grid.filter((_,i)=>i%2===0),grid.filter((_,i)=>i%2===1)).size;
   totals.strict_fixed+=fixed.K<start.K?1:0;totals.strict_flexible+=flexible.K<fixed.K?1:0;totals.primitive+=flexible.primitive===1?1:0;totals.all_active+=flexible.active.every(x=>x>0)?1:0;
   cases.push({ps,offsets,P:u.P,n,control,start,fixed,flexible});
 }}
 return {totals,cases};
}
console.log(JSON.stringify(experiment(),null,2));
