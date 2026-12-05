function primeTables(p,d) {
  const size=p**d;
  for(let code=1;code<size;code++) {
    if(code%p===0) continue;
    let tmp=code; const f=[];
    for(let k=0;k<d;k++){f.push(tmp%p);tmp=Math.floor(tmp/p);}
    let x=1; const seq=[];
    do {
      seq.push(x);
      const top=Math.floor(x/p**(d-1)); let v=0,old=x;
      for(let k=0;k<d;k++) {
        const prev=k===0?0:old%p;
        if(k>0) old=Math.floor(old/p);
        v+=((prev-top*f[k])%p+p)%p*p**k;
      }
      x=v;
    } while(x!==1);
    if(seq.length===size-1) return [seq,new Map(seq.map((x,i)=>[x,i]))];
  }
  throw Error('primitive polynomial');
}

function verify(p,s) {
  const q=p**s,ord=q**3-1,[exp,log]=primeTables(p,3*s),step=ord/(q-1);
  const mul=(a,b)=>a&&b?exp[(log.get(a)+log.get(b))%ord]:0;
  const inv=a=>exp[(ord-log.get(a))%ord];
  function add(x,y){if(p===2)return x^y;let z=0;for(let j=0;j<3*s;j++){z+=((x%p+y%p)%p)*p**j;x=Math.floor(x/p);y=Math.floor(y/p);}return z;}
  const neg=x=>mul(p-1,x),sub=(a,b)=>add(a,neg(b)),twice=x=>add(x,x),four=x=>twice(twice(x));
  const assert=(v,m)=>{if(!v)throw Error(q+' '+m);};
  const F=[0,...Array.from({length:q-1},(_,i)=>exp[i*step])],theta=exp[1],theta2=exp[2],theta3=exp[3];
  const xs=F.map(u=>add(theta,u)),S=new Set(); for(const x of xs)for(const y of xs)S.add(mul(x,y));
  let minpol=null;
  for(const a of F)for(const b of F)for(const c of F)if(add(add(theta3,mul(a,theta2)),add(mul(b,theta),c))===0)minpol=[a,b,c];
  const [g2,g1,g0]=minpol,shiftTypes=new Map(),apAt=new Set();
  for(const x of xs)for(const y of xs)if(x!==y){const h=mul(x,inv(y));shiftTypes.set(h,'true');apAt.add(h);}
  let exceptional=0,tables=0,totalRect=0;
  for(const t of F){
    const k=sub(g2,t),omega=sub(mul(t,k),g1),c3=sub(neg(mul(k,omega)),g0);
    const beta=add(theta2,mul(t,theta)),D=mul(add(theta,k),inv(c3)),B=F.map(i=>add(beta,i));
    const edge=B.map(x=>B.map(y=>S.has(mul(D,mul(x,y)))));
    const loops=F.map((_,i)=>edge[i][i]),m=loops.filter(Boolean).length;
    if(p===2){if(mul(k,k)===g1){assert(m===q,'all-loop binary type');exceptional++;}
      else assert(2*m===q,'regular binary loops');}
    else assert(Math.max(0,Math.abs(2*m-q)-4)**2<=9*q,'odd quartic Weil bound');
    let typeAP=0;
    for(let i=0;i<q;i++)for(let j=0;j<q;j++)if(i!==j){
      const h=mul(B[i],inv(B[j]));assert(!shiftTypes.has(h),'unique off class');shiftTypes.set(h,t);
      if(loops[i]&&loops[j]&&edge[i][j]){apAt.add(h);typeAP++;}
    }
    if(p===2&&t===0){const expected=m===q?q*(q-1)/2:s%2===0?q*q/8:q*(q-2)/8;assert(typeAP===expected,"rank-one exact AP count");}
    tables++;
  }
  if(p===2)assert(exceptional===1,'unique exceptional class');
  let count=0;
  for(const h of exp){if(h===1)continue;
    const upper=[...S].filter(x=>S.has(mul(x,h)));
    let n=0;for(const x of upper)if(S.has(mul(mul(x,h),h)))n++;
    assert(n===(apAt.has(h)?1:0),'exact AP identity');count+=n;
    for(const x of upper)for(const y of upper)if(x!==y){
      const u=mul(x,inv(y));assert(shiftTypes.get(h)===shiftTypes.get(u),'rectangle shift type');totalRect++;}
  }
  return {q,tables,threeAP:count,trueAP:q*(q-1),rectangleFaces:totalRect,exceptional};
}
const results=[[2,1],[2,2],[2,3],[2,4],[3,1],[5,1],[7,1],[11,1],[13,1],[17,1],[19,1]].map(([p,s])=>verify(p,s));
console.log(JSON.stringify(results,null,2));
