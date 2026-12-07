function replay(){
 let anchors=0, distances=0, comparisons=0, projections=0, grams=0, isotropic=0;
 const check=(x)=>{if(!x)throw Error("replay failure")};
 for(const p of [3,5,7,11]){
  const mod=x=>((x%p)+p)%p;
  const inv=x=>{for(let y=1;y<p;y++)if(mod(x*y)===1)return y;throw Error("nonunit")};
  const points=Array.from({length:p*p},(_,i)=>[i%p,Math.floor(i/p)]);
  const sq=(a,b)=>mod((a[0]-b[0])**2+(a[1]-b[1])**2);
  for(let a of points)for(let b of points){
   let d=sq(a,b);if(!d){isotropic++;continue}
   anchors++;let h=inv(d),dx=mod(b[0]-a[0]),dy=mod(b[1]-a[1]);
   const P=[a,b,points[mod(3*a[0]+b[1])*p+mod(a[1]+2*b[0])],points[mod(a[0]+b[0])*p+mod(a[1]-b[1])]];
   const Q=P.map(([x,y])=>[mod(h*(dx*(x-a[0])+dy*(y-a[1]))),mod(h*(dx*(y-a[1])-dy*(x-a[0])))]);
   check(Q[0][0]===0&&Q[0][1]===0&&Q[1][0]===1&&Q[1][1]===0);
   const old=[],now=[];
   for(let i=0;i<P.length;i++){
    check(mod(2*Q[i][0])===mod(1+sq(Q[0],Q[i])-sq(Q[1],Q[i])));projections++;
    for(let j=0;j<P.length;j++){
     const x=sq(P[i],P[j]),y=sq(Q[i],Q[j]);old.push(x);now.push(y);
     check(y===mod(h*x));distances++;
     check(mod(2*Q[i][1]*Q[j][1])===mod(sq(Q[0],Q[i])+sq(Q[0],Q[j])-y-2*Q[i][0]*Q[j][0]));grams++;
    }
   }
   for(let i=0;i<old.length;i++)for(let j=0;j<old.length;j++){check((old[i]===old[j])===(now[i]===now[j]));comparisons++}
  }
 }
 return {primes:[3,5,7,11],anchors,excluded_zero_norm_anchor_pairs:isotropic,distances,comparisons,projections,grams,failures:0};
}
console.log(JSON.stringify(replay()));
