"use strict";
// Independent integer table and actual cube face replay.
function replay(){
  const check=(x,msg)=>{if(!x)throw Error(msg)}, N=x=>BigInt(x);
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
  class R{
    constructor(n,d=1n){n=N(n);d=N(d);if(!d)throw Error("zero denom");if(d<0n){n=-n;d=-d}let g=gcd(n,d);this.n=n/g;this.d=d/g}
    add(b){return new R(this.n*b.d+b.n*this.d,this.d*b.d)}
    sub(b){return this.add(new R(-b.n,b.d))}
    mul(b){return new R(this.n*b.n,this.d*b.d)}
    div(b){return new R(this.n*b.d,this.d*b.n)}
    le(b){return this.n*b.d<=b.n*this.d}
    eq(b){return this.n===b.n&&this.d===b.d}
    abs(){return new R(this.n<0n?-this.n:this.n,this.d)}
  }
  const z=new R(0),o=new R(1),four=new R(4),mean=a=>a.reduce((s,x)=>s.add(x),z).div(new R(a.length));
  const counts={integer_tables:0,zero_tables:0,sign_tests:0,fourth_moment_checks:0,legal_q3:0,actual_cube_tables:0,eligible_graphs:0,face_families:0,local_faces:0,actual_replacements:0,local_covariance_checks:0,positive_window_checks:0,small_gap_families:0};
  const pairs=n=>Array.from({length:n},(_,i)=>Array.from({length:n-i-1},(_,j)=>[i,i+j+1])).flat();
  function table(n,w){
    const ps=pairs(n),K=w.reduce((a,b)=>a+N(b),0n),k=w.filter(x=>x>0).length;
    counts.integer_tables++;
    if(K===0n){counts.zero_tables++;return {K,k,D:z}}
    let d=Array(n).fill(0n);ps.forEach(([i,j],t)=>{d[i]+=N(w[t]);d[j]+=N(w[t])});
    const A=ps.map(([i,j],t)=>2n*K*N(w[t])-d[i]*d[j]);
    const diag=d.reduce((a,b)=>a+b*b,0n);
    const f2=2n*w.reduce((a,b)=>a+(2n*K*N(b))**2n,0n);
    const sig2=4n*A.reduce((a,b)=>a+b*b,0n);
    let D=0n,ex=0n,ex2=0n,ex4=0n;
    for(let m=0;m<1<<n;m++){
      let X=0n;ps.forEach(([i,j],t)=>{X+=((m>>i&1)===(m>>j&1)?2n:-2n)*A[t]});
      const debt=diag-X;if(debt>D)D=debt;
      ex+=X;ex2+=X*X;ex4+=X**4n;counts.sign_tests++;
    }
    check(ex===0n&&ex2===N(1<<n)*sig2,"Rademacher moments");
    check(ex4<=15n*N(1<<n)*sig2**2n,"fourth moment");
    check(D>=diag&&30n*D*D>=f2,"diagonal and Frobenius budget");
    check(60n*N(k)*D*D>=(2n*K)**4n,"support lower bound");
    counts.fourth_moment_checks++;
    return {K,k,D:new R(D,(2n*K)**2n)}
  }
  for(let n=2;n<=4;n++){const ps=pairs(n);for(let t=0;t<3**ps.length;t++){let x=t;const w=ps.map(()=>{let d=x%3;x=Math.floor(x/3);return d});table(n,w)}}
  for(let n=5;n<=10;n++)for(const kind of [0,1,2,3])table(n,pairs(n).map(([i,j])=>kind===0?1:kind===1?(i===0?3:0):kind===2?(i%2===0&&j===i+1?1:0):((i+3*j)%5)));
  const bit=(x,i)=>(x>>i)&1;
  function cube(n){
    const edges=[],index=new Map(),W=1<<(n-1),ps=pairs(n),faces=[];
    for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!bit(x,i)){const b=1n<<N(edges.length);edges.push([i,x,b]);index.set(`${i},${x}`,b)}
    const e=(i,x)=>index.get(`${i},${x&~(1<<i)}`);
    ps.forEach(([i,j],k)=>{for(let x=0;x<1<<n;x++)if(!bit(x,i)&&!bit(x,j))faces.push([k,e(i,x)|e(i,x^(1<<j))|e(j,x)|e(j,x^(1<<i))])});
    return {n,W,edges,ps,faces,e};
  }
  const pop=x=>{let n=0;while(x){x&=x-1n;n++}return n};
  const legal=(C,g)=>C.faces.every(([,f])=>(g&f)!==f);
  function stats(C,g){
    const w=Array(C.ps.length).fill(0);for(const [k,f] of C.faces)if(!(g&f))w[k]++;
    const K=w.reduce((a,b)=>a+b,0);
    return {w,K,delta:new R(2*pop(g)-C.edges.length,2*C.edges.length),v:new R(K,C.faces.length)};
  }
  function replace(C,g,S){
    let h=0n;for(const [i,x,b] of C.edges){
      const keep=bit(S,i)?!!(g&b):pop(N(x))%2===0;
      if(keep)h|=b;
    }return h;
  }
  function restrictions(C,g,D){
    const out=[];
    for(let S=0;S<1<<C.n;S++)if(pop(N(S))===D.n){
      const axes=Array.from({length:C.n},(_,i)=>i).filter(i=>bit(S,i));
      const lift=x=>axes.reduce((a,i,j)=>a|(bit(x,j)<<i),0);
      for(let fixed=0;fixed<1<<C.n;fixed++)if(!(fixed&S)){
        let h=0n;
        for(const [i,x,b] of D.edges)if(g&C.e(axes[i],fixed|lift(x)))h|=b;
        out.push(h);
      }
    }return out;
  }
  function graph(C,g){
    check(legal(C,g),"input square free");const st=stats(C,g);table(C.n,st.w);counts.actual_cube_tables++;
    if(st.K===0||st.delta.n<=0n)return;
    counts.eligible_graphs++;const lam=st.delta.div(st.v);
    for(let m=2;m<=C.n;m++){
      const D=cube(m),fs=restrictions(C,g,D),ss=fs.map(h=>stats(D,h));
      check(mean(ss.map(s=>s.delta)).eq(st.delta)&&mean(ss.map(s=>s.v)).eq(st.v),"face means");
      let B=null;
      for(const h of fs)for(let S=0;S<1<<m;S++){
        const r=replace(D,h,S);check(legal(D,r),"replacement square free");
        const t=stats(D,r),val=t.delta.sub(lam.mul(t.v));if(B===null||B.le(val))B=val;
        counts.actual_replacements++;
      }
      const theta=four.mul(B).div(st.delta).sub(o),losses=[];
      check(z.le(theta),"theta nonnegative");
      for(const s of ss){
        const t=table(m,s.w),loss=s.v.mul(t.D),debt=B.sub(s.delta.div(new R(2)).sub(lam.mul(s.v).div(four)));
        check(loss.le(new R(16).mul(debt).div(lam)),"face covariance");
        losses.push(loss);counts.local_faces++;counts.local_covariance_checks++;
      }
      check(mean(losses).div(st.v).le(four.mul(theta)),"averaged covariance");
      const M=st.v.mul(new R(D.faces.length));
      const l=o.sub(mean(ss.map(s=>s.v.div(st.v).sub(o).abs())));
      if(l.n>0n){check(l.mul(l).le(new R(1024).mul(theta).mul(theta).mul(M)),"integer window");counts.positive_window_checks++}
      if(theta.le(new R(1,16)))counts.small_gap_families++;
      counts.face_families++;
    }
  }
  const C3=cube(3);
  for(let g=0n;g<1n<<N(C3.edges.length);g++)if(legal(C3,g)){counts.legal_q3++;graph(C3,g)}
  let seed=123456789;
  const next=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  for(const n of [4,5]){
    const C=cube(n);
    for(let t=0;t<(n===4?80:24);t++){
      const order=C.edges.map((_,i)=>i);
      for(let j=order.length-1;j>0;j--){const k=next()%(j+1);[order[j],order[k]]=[order[k],order[j]]}
      let g=0n;for(const j of order){const h=g|C.edges[j][2];if(legal(C,h))g=h}
      graph(C,g);
    }
  }
  const C5=cube(5),g=0xb6df79ef7a97e95cbff4n;check(pop(g)===55&&stats(C5,g).K===1,"Q5 witness");graph(C5,g);
  return counts;
}
console.log(JSON.stringify(replay(),null,2));
