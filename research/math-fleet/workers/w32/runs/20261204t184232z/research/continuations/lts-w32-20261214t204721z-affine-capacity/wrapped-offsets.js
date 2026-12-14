function wrappedExperiment(){
 const N=(x,y)=>x*x-x*y+y*y, mod=(x,p)=>((x%p)+p)%p, gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const mul=([a,b],[x,y])=>[a*x-b*y,a*y+b*x-b*y];
 function inv(a,p){for(let x=1;x<p;x++)if(a*x%p===1)return x;throw Error("inverse")}
 const cases=[];let total={edges:0,vector_labels:0,collision_cell_pairs:0,short_height_failed:0,two_cap_failed:0,primitive:0,active:0};
 for(const ps of [[7,13,19],[7,13,97],[7,13,61,97,193]]){
  let P=ps.reduce((x,y)=>x*y,1),rs=ps.map(p=>Array.from({length:p},(_,i)=>i).find(r=>mod(r*r+r+1,p)===0)),g=[1,0];
  for(let i=0;i<ps.length;i++){let p=ps[i],z;for(let x=-Math.ceil(2*Math.sqrt(p));x<=2*Math.sqrt(p)&&!z;x++)for(let y=-Math.ceil(2*Math.sqrt(p));y<=2*Math.sqrt(p);y++)if(N(x,y)===p&&mod(x+rs[i]*y,p)===0){z=[x,y];break}if(!z)throw Error("generator");g=mul(g,z)}
  const tags=ps.length===3?[[0,3],[1,6]]:[[0,6],[1,24]];
  function cell(tag,k){let h=0;ps.forEach((p,i)=>{if(tag>>i&1)h=mod(h+(P/p)*inv(mod(P/p,p),p),P)});let [a,b]=g;let i0=Math.round(-(a-b)*h/P),j0=Math.round(b*h/P);let [x0,y0]=mul(g,[i0,j0]);x0+=h;let out=[];
    for(let i=-Math.floor(k/2);i<Math.ceil(k/2);i++)for(let j=-Math.floor(k/2);j<Math.ceil(k/2);j++){let [x,y]=mul(g,[i,j]);let z={x:x+x0,y:y+y0,tag};if(!ps.every((p,t)=>mod(z.x+rs[t]*z.y,p)===(tag>>t&1)))throw Error("offset");out.push(z)}return out;
  }
  for(let k of [8,16,24])for(let r of [1,Math.floor(k/4)]){
   let As=[cell(tags[0][0],k),cell(tags[0][1],r)],Bs=[cell(tags[1][0],k),cell(tags[1][1],r)],A=As.flat(),B=Bs.flat();let labels=new Set,allAlt=new Set,active=ps.map(()=>0),rows=[],major=new Set,rare=new Set;
   for(let i=0;i<2;i++)for(let j=0;j<2;j++){
     let U=As[i],V=Bs[j],Q=ps.reduce((q,p,t)=>q*(((U[0].tag>>t&1)!==(V[0].tag>>t&1))?p:1),1),Z=new Map,H=new Set;let max=0;
     for(let a of U)for(let b of V){let x=b.x-a.x,y=b.y-a.y,l=N(x,y);labels.add(l);H.add(l);Z.set(x+","+y,[x,y]);max=Math.max(max,l);if(!ps.some(p=>l%p===0))throw Error("coverage");for(let t=0;t<ps.length;t++)if(l%ps[t]===0)active[t]++}
     // Independent complete rectangular difference enumeration. Recover the offset using first points,
     // then all differences of rectangular index intervals (not sampled edges).
     let ku=i?r:k,kv=j?r:k,[dx,dy]=[V[0].x-U[0].x,V[0].y-U[0].y],alt=new Set,counts=new Map;
     for(let u=-(ku-1);u<=kv-1;u++)for(let v=-(ku-1);v<=kv-1;v++){let [x,y]=mul(g,[u,v]);let xx=BigInt(x+dx),yy=BigInt(y+dy),l=Number(((2n*xx-yy)**2n+3n*yy*yy)/4n);alt.add(l);allAlt.add(l);counts.set(l,(counts.get(l)||0)+1)}
     if(alt.size!==H.size||[...alt].some(l=>!H.has(l))||Z.size!==(ku+kv-1)**2)throw Error("replay");
     if(i===0&&j===0)for(let l of H)major.add(l);else for(let l of H)rare.add(l);
     let fiber=Math.max(...counts.values()),inj=4*max<P*Q,two=3*max<P*Q*Q;
     if(inj&&fiber>1||two&&fiber>2)throw Error("bound");
     total.vector_labels+=H.size;total.collision_cell_pairs+=fiber>1?1:0;total.short_height_failed+=!inj?1:0;total.two_cap_failed+=!two?1:0;
     rows.push({i,j,Q,K:H.size,distinct_vectors:Z.size,max_fiber:fiber,max_label:max,injective_height:inj,two_cap_height:two})
   }
   if(allAlt.size!==labels.size||[...allAlt].some(l=>!labels.has(l)))throw Error("replay total");
   let primitive=[...labels].reduce(gcd,0),radius2=Math.max(...A.concat(B).map(z=>N(z.x,z.y))),rareNew=[...rare].filter(l=>!major.has(l)).length;
   let n=A.length;total.edges+=n*n;total.primitive+=primitive===1?1:0;total.active+=active.every(x=>x>0)?1:0;
   // Star mismatch cover: every selected prime must appear on a mismatch of largest-cell star.
   let star=rows.filter(x=>x.i===0||x.j===0);
   if(!ps.every(p=>star.some(x=>x.Q%p===0)))throw Error("star coverage");
   let starBound=Math.max(...star.map(x=>Math.ceil(((x.i?r:k)**2+(x.j?r:k)**2-1)/(x.injective_height?1:x.two_cap_height?2:Math.max(2,Math.floor(Math.cbrt(287*x.max_label/(P*x.Q*x.Q))))))));
   if(starBound>labels.size)throw Error("star bound");
   cases.push({ps,P,k,r,n,K:labels.size,major:major.size,rareNew,primitive,active,subperiod:radius2<P*P,starBound,rows,A,B});
  }
 }
 return {total,cases}
}
console.log(JSON.stringify(wrappedExperiment(),null,2));
