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

function check(ok,msg){if(!ok)throw Error(msg);}
const mod=(a,q)=>(a%q+q)%q;
const gcd=(x,y)=>{x=Math.abs(x);y=Math.abs(y);while(y){const z=x%y;x=y;y=z;}return x;};
function cubeMoment(A) {
  const signed=new Map(),sorted=new Set();
  for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
    const t=A[i]+A[j]+A[k];check(!sorted.has(t),'unordered integer B3');sorted.add(t);
  }
  for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)for(let k=0;k<A.length;k++){
    const t=A[i]+A[j]+A[k],w=((i+j+k)%2)?-1:1;signed.set(t,(signed.get(t)||0)+w);
  }
  const sixth=[...signed.values()].reduce((a,b)=>a+b*b,0);
  check(sixth<=6*A.length**3,'weighted sixth moment');return sixth;
}
function checkBohr(A,M,N,p,q) {
  const pts=A.filter(x=>x<=M),res=z=>mod(p*z,q);
  let Q=1;while(N*Math.min(res(Q),q-res(Q))>2*q)Q++;
  let arcs=0,cells=0,largest=0;
  for(const left of pts) {
    const anchor=res(left),chosen=pts.filter(x=>N*mod(res(x)-anchor,q)<=2*q);
    arcs++;largest=Math.max(largest,chosen.length);
    for(let j=0;j<16;j++){
      const T=chosen.filter(x=>Math.min(15,Math.floor(16*x/(M||1)))===j);
      if(T.length<=1)continue;
      cells++;
      const a0=T[0],lift=x=>p*x-(anchor+mod(res(x)-anchor,q)),b0=lift(a0)/q;
      const a1=T[1],d=a1-a0,k=lift(a1)/q-b0,g=gcd(d,k),den=Math.abs(d/g),num=k*Math.sign(d)/g;
      check(Number.isInteger(num)&&den>=Q,'primitive denominator');
      for(const a of T) {
        const e=a-a0,l=lift(a)/q-b0;
        check(d*l===e*k&&e%den===0,'integer determinant collinearity');
      }
      const span=Math.floor((Math.max(...T)-Math.min(...T))/den);
      check(T.length*(T.length+1)*(T.length+2)<=6*(3*span+1),'packing on primitive progression');
    }
  }
  return {size:pts.length,arcs,cells,largest,Q};
}
const curves=[];
for(const p of [3,5,7,11,13,17,19,23,29,31]){
  const [seq,lg]=primeTables(p,3),N=p**3-1,A=[];
  for(let x=0;x<p;x++)A.push(lg.get(p+x));A.sort((x,y)=>x-y);
  const sixth=cubeMoment(A),stats=[];
  for(const [u,v] of [[1,65537],[32768,65537],[27146,65537],[113,355],[103,193],[13,34],[1,1]]){
    for(const M of [N,Math.floor(N/2),Math.floor(Math.sqrt(N))])stats.push(checkBohr(A,M,N,u,v));
  }
  curves.push({p,N,sixth,arcs:stats.reduce((a,b)=>a+b.arcs,0),nontrivial_cells:stats.reduce((a,b)=>a+b.cells,0)});
}
console.log(JSON.stringify(curves,null,2));
