function replay(){
  const roots=[2n,3n,5n,6n,7n,10n,11n,12n,13n,14n,15n,17n];
  let cases=0,coordinates=0,comparisons=0,equalities=0,derivative=0,negative=0,controls=0;
  const add=(a,b)=>a.map((v,i)=>v+b[i]), neg=a=>a.map(v=>-v), sub=(a,b)=>add(a,neg(b)), scale=(s,a)=>a.map(v=>s*v);
  const eq=(a,b)=>a.every((v,i)=>v===b[i]), zero=[0n,0n,0n];
  for(const u of roots){
    const mul=(a,b)=>{let out=[0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++){let k=i+j;out[k%3]+=a[i]*b[j]*(k>=3?u:1n)}return out};
    const sq=a=>mul(a,a);
    const dist=(p,q)=>add(sq(sub(p[0],q[0])),sq(sub(p[1],q[1])));
    for(let h=-5n;h<=5n;h++){
      if(h===0n)continue;
      for(let k=-4n;k<=4n;k++){
        for(const m of [-3n,-1n,1n,2n]){
          const d=h*m, H=[-k,1n,0n], dh=scale(d,H);
          if(eq(dh,zero))throw Error("zero scale");
          const a=[h,k,1n],b=[k-1n,2n,h], P=[[zero,zero],[a,b],[neg(a),neg(b)],[b,neg(a)],[neg(b),a],[add(a,b),sub(a,b)]];
          const Q=P.map(p=>p.map(x=>scale(m,mul(H,x))));
          cases++; if(d<0n||h<0n)negative++;
          for(let i=0;i<P.length;i++)for(let j=0;j<2;j++){
            if(!eq(scale(h,Q[i][j]),mul(dh,P[i][j])))throw Error("coordinate transport");coordinates++;
          }
          if(eq([0n,0n,3n*d],zero))throw Error("simple root lost");
          derivative++;
          const orig=[],image=[];
          for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++){
            const o=dist(P[i],P[j]), q=dist(Q[i],Q[j]);
            if(!eq(scale(h*h,q),mul(sq(dh),o)))throw Error("scale");
            orig.push(o);image.push(q);
          }
          for(let i=0;i<orig.length;i++)for(let j=0;j<orig.length;j++){
            const he=eq(orig[i],orig[j]);
            if(he!==eq(image[i],image[j]))throw Error("profile");
            comparisons++;if(he)equalities++;
          }
        }
      }
    }
    if(!eq(scale(0n,[1n,1n,0n]),zero))throw Error("guard");
    controls++;
  }
  return {cases,coordinates,comparisons,equalities,derivative,negative,controls};
}
console.log(JSON.stringify(replay()));
