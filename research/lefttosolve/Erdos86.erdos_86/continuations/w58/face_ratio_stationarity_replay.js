"use strict";

// Exact rational finite replay for face-scale vacancy ratio stationarity.
function replay(){
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t}return a};
  class R {
    constructor(n,d=1){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);this.n=n/g;this.d=d/g}
    add(b){return new R(this.n*b.d+b.n*this.d,this.d*b.d)}
    neg(){return new R(-this.n,this.d)}
    sub(b){return this.add(b.neg())}
    mul(b){return new R(this.n*b.n,this.d*b.d)}
    div(b){return new R(this.n*b.d,this.d*b.n)}
    abs(){return this.n<0n?this.neg():this}
    le(b){return this.n*b.d<=b.n*this.d}
    eq(b){return this.n===b.n&&this.d===b.d}
    sgn(){return this.n<0n?-1:this.n>0n?1:0}
  }
  const z=new R(0),o=new R(1),h=new R(1,2),four=new R(4),two=new R(2);
  const sum=xs=>xs.reduce((a,b)=>a.add(b),z);
  const mean=xs=>sum(xs).div(new R(xs.length));
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const bit=(u,i)=>(u>>i)&1;
  const pop=u=>{let s=0;while(u){s+=u&1;u>>>=1}return s};
  const cubes=new Map();
  function cube(n){
    if(cubes.has(n))return cubes.get(n);
    const edges=[],lookup=new Map(),faces=[],rows=Array(n).fill(0n),parity=Array(n).fill(0n);
    for(let i=0;i<n;i++)for(let u=0;u<1<<n;u++)if(!bit(u,i)){
      const b=1n<<BigInt(edges.length);edges.push([u,i,b]);lookup.set(`${u},${i}`,b);rows[i]|=b;if(pop(u)%2===0)parity[i]|=b;
    }
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let u=0;u<1<<n;u++)if(!bit(u,i)&&!bit(u,j)){
      faces.push([i,j,lookup.get(`${u},${i}`)|lookup.get(`${u^(1<<j)},${i}`)|lookup.get(`${u},${j}`)|lookup.get(`${u^(1<<i)},${j}`)]);
    }
    const C={n,edges,lookup,faces,rows,parity};cubes.set(n,C);return C;
  }
  function stat(C,mask){
    const row=Array(C.n).fill(0),q=Array.from({length:C.n},()=>Array(C.n).fill(0));
    let e=0,v=0;
    for(const [u,i,b] of C.edges)if(mask&b){row[i]++;e++}
    for(const [i,j,b] of C.faces){assert((mask&b)!==b,"full square");if(!(mask&b)){q[i][j]++;q[j][i]++;v++}}
    const d=new R(2*e-C.edges.length,2*C.edges.length),V=new R(v,C.faces.length);
    return {d,V,v,row,q};
  }
  function replace(C,mask,S){let x=0n;for(let i=0;i<C.n;i++)x|=bit(S,i)?mask&C.rows[i]:C.parity[i];return x}
  function restrictions(C,mask,m){
    const D=cube(m),out=[];
    for(let S=0;S<1<<C.n;S++)if(pop(S)===m){
      const ax=Array.from({length:C.n},(_,i)=>i).filter(i=>bit(S,i));
      for(let fixed=0;fixed<1<<C.n;fixed++)if(!(fixed&S)){
        let f=0n;
        for(const [u,i,b] of D.edges){
          let x=fixed;for(let k=0;k<m;k++)if(bit(u,k))x|=1<<ax[k];
          if(mask&C.lookup.get(`${x},${ax[i]}`))f|=b;
        }
        out.push({mask:f,fixed,S});
      }
    }
    return out;
  }
  const counts={legal_q3:0,eligible_graphs:0,eligible_by_dimension:{},face_families:0,face_count:0,actual_replacements:0,weighted_mark_tests:0,finite_bounds:0,small_gap_families:0,quantization_checks:0};
  function check(C,mask){
    const G=stat(C,mask);
    if(G.d.sgn()<=0||G.v===0)return;
    counts.eligible_graphs++;counts.eligible_by_dimension[C.n]=(counts.eligible_by_dimension[C.n]||0)+1;
    const lam=G.d.div(G.V);
    for(let m=2;m<=C.n;m++){
      const D=cube(m),faces=restrictions(C,mask,m),local=faces.map(F=>({...F,...stat(D,F.mask)}));
      assert(mean(local.map(F=>F.d)).eq(G.d),"unbiased edge mean");
      assert(mean(local.map(F=>F.V)).eq(G.V),"unbiased vacancy mean");
      let B=null;
      for(const F of local)for(let S=0;S<1<<m;S++){
        const T=stat(D,replace(D,F.mask,S)),price=T.d.sub(lam.mul(T.V));
        if(B===null||B.le(price))B=price;
        counts.actual_replacements++;
      }
      const gap=B.sub(G.d.div(four));
      assert(z.le(gap),"nonnegative gap");
      const debts=[],misalign=[],rdev=[],vdev=[],Adev=[],losses=[];
      for(const F of local){
        counts.face_count++;
        const A=F.d.mul(h).sub(lam.mul(F.V).div(four)),debt=B.sub(A);
        assert(z.le(debt),"local debt");
        debts.push(debt);Adev.push(A.sub(G.d.div(four)).abs());
        rdev.push(F.d.sub(G.d).abs());vdev.push(F.V.sub(G.V).abs());
        const g=F.row.map((c,i)=>new R(2*c-(1<<(m-1)),2*(1<<(m-1))).sub(lam.mul(new R(F.q[i].reduce((a,b)=>a+b,0),(m-1)*(1<<(m-2))))));
        assert(mean(g).eq(F.d.sub(lam.mul(F.V))),"local row marginal");
        misalign.push(mean(g.map(x=>x.abs())));
        let worst=z;
        const marks=[g.map(x=>new R(x.sgn())),Array(m).fill(o),Array.from({length:m},(_,i)=>new R((i+F.fixed+F.S)%3-1))];
        for(let mark=0;mark<1<<m;mark++)marks.push(Array.from({length:m},(_,i)=>new R(bit(mark,i)?1:-1)));
        for(const b of marks){
          const Q=sum(Array.from({length:m},(_,i)=>sum(Array.from({length:m},(_,j)=>new R(F.q[i][j],2*D.faces.length).mul(b[i]).mul(b[j])))));
          const L=mean(b.map((x,i)=>x.mul(g[i])));
          for(const a of [new R(1,4),h]){
            assert(a.mul(L.abs()).le(debt.add(lam.mul(a).mul(a).mul(Q))),"marked price comparison");
            counts.weighted_mark_tests++;
          }
          const c=F.v?sum(b.map((x,i)=>x.mul(new R(F.q[i].reduce((a,b)=>a+b,0),2*F.v)))):z;
          const residual=Q.sub(F.V.mul(c).mul(c));
          const loss=residual.sgn()<0?residual.neg():z;
          if(worst.le(loss))worst=loss;
          assert(loss.le(new R(16).mul(debt).div(lam)),"centered local covariance");
        }
        losses.push(worst);
      }
      assert(mean(debts).eq(gap),"mean debt");
      const M=mean(misalign),AD=mean(Adev),RD=mean(rdev),VD=mean(vdev),LD=mean(losses);
      for(const a of [new R(1,4),h]){
        assert(M.le(gap.div(a).add(G.d.mul(a))),"relative L1 row budget");
        counts.finite_bounds++;
      }
      assert(AD.le(two.mul(gap)),"price concentration");
      assert(RD.le(new R(8).mul(gap).add(M)),"edge concentration");
      assert(lam.mul(VD).le(new R(8).mul(gap).add(two.mul(M))),"vacancy concentration");
      assert(LD.le(new R(16).mul(gap).div(lam)),"integrated covariance");
      counts.finite_bounds+=4;
      if(gap.le(G.d.div(four))){
        counts.small_gap_families++;
        assert(M.mul(M).le(four.mul(gap).mul(G.d)),"optimized L1 row bound");
      }
      if(G.V.mul(new R(D.faces.length)).le(o)){
        const prob=new R(local.filter(F=>!F.v).length,local.length);
        assert(o.sub(G.V.mul(new R(D.faces.length))).le(prob),"vacancy quantization");
        assert(two.mul(prob).mul(G.V).le(VD),"vacancy zero mass lower bound");
        counts.quantization_checks++;
      }
      counts.face_families++;
    }
  }
  const C3=cube(3);
  for(let k=0;k<1<<C3.edges.length;k++){
    const mask=BigInt(k);
    if(C3.faces.some(([i,j,b])=>(mask&b)===b))continue;
    counts.legal_q3++;check(C3,mask);
  }
  // Deterministic greedy saturated Q4/Q5 samples; alternate random deletions.
  let seed=271828183;
  function next(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
  for(const n of [4,5]){
    const C=cube(n);
    for(let t=0;t<(n===4?160:40);t++){
      let order=C.edges.map((_,k)=>k);
      for(let k=order.length-1;k>0;k--){const j=next()%(k+1);[order[k],order[j]]=[order[j],order[k]]}
      let mask=0n;
      for(const k of order){const b=C.edges[k][2],x=mask|b;if(!C.faces.some(([i,j,f])=>(x&f)===f))mask=x}
      check(C,mask);
      if(t%4===0){const present=C.edges.filter(([u,i,b])=>mask&b);check(C,mask^present[next()%present.length][2])}
    }
  }
  // Known 55-edge Q5 witness, axis-major bits, with one vacancy.
  const C5=cube(5),w=0xb6df79ef7a97e95cbff4n;
  const st=stat(C5,w);assert(st.v===1&&st.row.reduce((a,b)=>a+b,0)===55,"known witness");
  check(C5,w);
  return counts;
}
console.log(JSON.stringify(replay(),null,2));
