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
  const q=p**s,order=q**3-1,[exp,log]=primeTables(p,3*s),step=order/(q-1);
  const check=(ok,msg)=>{if(!ok) throw Error(q+' '+msg);};
  function plus(x,y) {
    if(p===2) return x^y;
    let z=0;for(let j=0;j<3*s;j++){z+=((x%p+y%p)%p)*p**j;x=Math.floor(x/p);y=Math.floor(y/p);}return z;
  }
  const mul=(x,y)=>x&&y?exp[(log.get(x)+log.get(y))%order]:0;
  const pow=(x,k)=>k===0?1:x?exp[log.get(x)*k%order]:0;
  const inv=x=>pow(x,order-1), sub=(x,y)=>plus(x,mul(p-1,y));
  const F=[0,...Array.from({length:q-1},(_,i)=>exp[i*step])],theta=exp[1],theta2=exp[2];
  const monics=new Map(),xs=F.map(a=>plus(theta,a)),S=new Set(),trueH=new Set(),doubles=new Set();
  for(const a of F) for(const b of F) monics.set(plus(plus(a,mul(b,theta)),theta2),[a,b]);
  for(const x of xs) for(const y of xs) {S.add(mul(x,y));trueH.add(mul(x,inv(y)));doubles.add(mul(x,x));}
  let off=0,rankOne=0,rankTwo=0,half=0,quarter=0,odd=0,isolated=0;
  function trace(x) {let z=0;for(let k=0;k<s;k++){z=plus(z,x);x=mul(x,x);}return z;}
  for(const alpha of exp) {
    if(F.includes(alpha)) continue;
    const line=[...monics.keys()].filter(x=>monics.has(mul(x,alpha)));
    check(line.length===q,'ambient line');
    const P0=line[0],lv=sub(line[1],P0),Z=F.map(v=>plus(P0,mul(v,lv)));
    const mult=F.map(u=>plus(1,mul(u,sub(alpha,1))));
    const grid=mult.map(g=>Z.map(z=>mul(z,g)));
    const split=grid.map(row=>row.map(z=>S.has(z)));
    const one=F.indexOf(1),n=Z.filter((_,j)=>split[0][j]&&split[one][j]).length;
    if(trueH.has(alpha)) {check(split.every(c=>c.every(Boolean)),'true complete grid');continue;}
    off++;
    const third=split.map(col=>Z.filter((_,j)=>split[0][j]&&split[one][j]&&col[j]).length);
    if(q<=5) {
      for(const k of exp) if(!mult.includes(k)) {
        const copies=Z.filter((z,j)=>split[0][j]&&split[one][j]&&S.has(mul(k,z))).length;
        check(copies<=1,'outside pencil');isolated++;
      }
    }
    if(p!==2) {
      let total=third.reduce((a,b)=>a+b,0);check(2*total>=(q-1)*n&&2*total<=(q+1)*n,'odd mean');
      const degree=new Map(),edgeIds=new Set();
      for(const col of grid) {
        const coeff0=monics.get(col[0]),coeff1=monics.get(col[one]);
        const l0=sub(coeff1[0],coeff0[0]),l1=sub(coeff1[1],coeff0[1]);
        const A=mul(l1,l1),B=sub(mul(2,mul(l1,coeff0[1])),mul(4%p,l0)),C=sub(mul(coeff0[1],coeff0[1]),mul(4%p,coeff0[0]));
        const roots=F.filter(v=>!plus(C,mul(v,plus(B,mul(A,v))))).map(String);
        if(!A) roots.push('infinity');
        if(!roots.length) {let id=mul(B,inv(A))+','+mul(C,inv(A));roots.push(id+'+i',id+'-i');}
        check(roots.length===2&&roots[0]!==roots[1],'two simple geometric roots');
        const edge=roots.sort().join('/');check(!edgeIds.has(edge),'parallel edges');edgeIds.add(edge);
        for(const v of roots) degree.set(v,(degree.get(v)||0)+1);
      }
      check([...degree.values()].every(k=>k<=2)&&(degree.get('infinity')||0)<=1,'branch graph degree');odd++;continue;
    }
    const dbl=grid.map(col=>col.map(z=>doubles.has(z))), us=dbl.findIndex(col=>col.every(Boolean));
    const vs=Z.findIndex((z,j)=>dbl.every(col=>col[j]));
    check((us>=0)===(vs>=0),'paired universal col and row');
    check(third.reduce((a,b)=>a+b,0)===q*(n+(vs>=0?1:0))/2,'binary mean');
    if(vs<0) {
      let labels=new Set();
      for(const col of dbl) {const ws=col.map((mark,j)=>mark?j:-1).filter(j=>j>=0);check(ws.length<=1,'single branch');labels.add(ws[0]??'infinity');}
      check(labels.size===q,'distinct branch values');rankTwo++;continue;
    }
    rankOne++;check(trueH.has(pow(alpha,(order+1)/2)),'square true ratio');
    const gammas=[];
    for(let i=0;i<q;i++) {
      if(i===us) {gammas.push(0);continue;}
      const [a,b]=monics.get(grid[i][0]),[a1,b1]=monics.get(grid[i][one]);
      const B=sub(b1,b),d1=sub(a1,a),ds=monics.get(grid[i][vs])[0];
      gammas.push(plus(mul(pow(ds,q/2),inv(B)),mul(d1,inv(mul(B,B)))));
    }
    check(new Set(gammas).size===q,'all trace labels');
    for(let i=0;i<q;i++) for(let j=0;j<q;j++) {
      const t=j===vs?0:inv(sub(F[j],F[vs]));
      check(split[i][j]===!trace(mul(gammas[i],t)),'exact orthogonality matrix');
    }
    if(us===0||us===one) {check(2*n===q,'binary half');half++;}
    else {check(4*n===q,'binary quarter');quarter++;}
  }
  if(p===2) check(rankOne===q*(q-1)&&half===2*(q-1)&&quarter===(q-2)*(q-1),'global census');
  return {q,off,rankOne,rankTwo,half,quarter,odd,isolated};
}
const results=[[2,1],[2,2],[2,3],[2,4],[3,1],[5,1],[7,1],[11,1]].map(([p,s])=>verify(p,s));
console.log(JSON.stringify(results,null,2));
