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

function check(ok,msg) {if(!ok) throw Error(msg);}
function model(p,s) {
  const q=p**s,d=4*s,[seq,lg]=primeTables(p,d),ord=q**4-1,M=ord/(q-1),gap=q*q+1;
  const mul=(a,b)=>a&&b?seq[(lg.get(a)+lg.get(b))%ord]:0;
  const pow=(a,n)=>n===0?1:a?seq[(lg.get(a)*n)%ord]:0;
  function add(a,b) {
    if(p===2) return a^b;
    let z=0;for(let k=0;k<d;k++){z+=((a%p+b%p)%p)*p**k;a=Math.floor(a/p);b=Math.floor(b/p);}return z;
  }
  const neg=a=>mul(p-1,a),sub=(a,b)=>add(a,neg(b)),twice=a=>add(a,a),four=a=>twice(twice(a));
  const base=[0,...Array.from({length:q-1},(_,i)=>seq[i*M])];
  let clouds=0, separated=0, one=0, two=0, plus=0, minus=0;
  for(const e of [...Array(Math.min(14,M-1))].map((_,k)=>k+1)) {
    if(e%gap===0) continue;clouds++;
    const a=seq[e],b=pow(a,q),c=pow(b,q),d4=pow(c,q);
    const f0=mul(a,c),f1=neg(add(a,c)),g0=mul(b,d4),g1=neg(add(b,d4));
    const A=sub(mul(f1,f1),four(f0)),B=sub(twice(mul(f1,g1)),four(add(f0,g0))),C=sub(mul(g1,g1),four(g0));
    check(A&&C,'fixed eigenpoint cannot be a branch');
    const pts=[0,...base.map(x=>lg.get(add(a,x))%M)], sums=new Map();
    for(const x of pts) for(const y of pts) {const z=(x+y)%M,k=z%gap;if(!sums.has(k)) sums.set(k,new Set());sums.get(k).add(z);}
    const large=[...sums.entries()].filter(([k,S])=>S.size>1);
    check(large.length===1,'unique fiber above quotient center');const [center,S]=large[0];
    const qp=new Set(pts.map(x=>x%gap)), refl=x=>(center-x+gap)%gap;
    check(qp.size===q+1&&[...qp].every(x=>qp.has(refl(x))),'central reflection on quotient');
    const branch=[...qp].filter(x=>x===refl(x)).length;
    check(S.size===(q+1+branch)/2,'splitting support size');
    for(let j=1;j<q+1;j++) {
      const h=j*gap,l=seq[h],u=mul(l,pow(pow(l,q),ord-1));
      const r=[...S].filter(x=>S.has((x+h)%M)).length;
      const both=p!==2 && u===neg(1)&&!B;
      const overlap=p!==2 && !!B && mul(mul(A,C),pow(add(1,u),2))===mul(u,pow(B,2));
      if(both) {
        two++;check(r===branch,'nonsplit common-branch-set twist');
        if(r===S.size) plus++;else minus++;
      } else if(overlap) {
        one++;check(4*r>=q+1 && 4*r<=q+13,'one common branch, genus zero');
      } else {
        separated++;
        check(Math.max(0,q+1-4*r)**2<=4*q && Math.max(0,4*r-(q+1)-(p===2?4:8))**2<=4*q,'disjoint branch Hasse bound');
      }
    }
  }
  return {q,clouds,separated,one,two,plus,minus};
}
const results=[[2,1],[2,2],[2,3],[3,1],[5,1],[7,1],[11,1],[13,1]].map(([p,s])=>model(p,s));
console.log(JSON.stringify(results,null,2));
