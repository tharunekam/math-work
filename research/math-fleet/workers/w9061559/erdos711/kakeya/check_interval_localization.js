// Deterministic replay of the finite arithmetic checks in IntervalLocalization.md.
// node check_interval_localization.js
let configs=0,copies=0,blockChecks=0,integerBoundChecks=0;
for(let s=1;s<=4;s++)
for(let L=1;L<=4;L++)
for(let k=L+1;k<=3*(L+1)+2;k++)
for(let mask=1;mask<1<<(s+1);mask++)
for(let seed=0;seed<9;seed++){
  const D=Array.from({length:s+1},(_,i)=>s+i).filter((d,i)=>mask>>i&1);
  const W=2*(L+1)*s,Q=Math.floor(k/(L+1)),A=new Set(),byBlock=new Map();
  const T=[...new Set([0,Math.floor(L/2),L])];
  for(const d of D){
    const start=(seed*13+d*d*7+seed*d*3)%(4*W+1)-2*W;
    for(let j=0;j<k;j++) A.add(start+j*d);
    for(let h=0;h<Q;h++){
      const x=start+h*(L+1)*d,i=Math.floor(x/W);
      const v=byBlock.get(i)||new Map();
      v.set(d,(v.get(d)||0)+1);byBlock.set(i,v);
      for(const t of T){
        const p=x+t*d;
        if(p<i*W||p>=(i+2)*W)throw Error("containment");
      }
      copies++;
    }
  }
  let sumM=0,sumA=0;
  for(const [i,v] of byBlock){
    const B=[...A].filter(x=>i*W<=x&&x<(i+2)*W);
    for(const [d,c] of v){
      if(c>2)throw Error("multiplicity");
      if(!B.some(x=>T.every(t=>A.has(x+t*d)&&x+t*d<(i+2)*W)))throw Error("missing witness");
    }
    sumM+=v.size;sumA+=B.length;blockChecks++;
  }
  if(2*sumM<D.length*Q||sumA>2*A.size)throw Error("double count");
  if(16*A.size*A.size<Q*Q*D.length)throw Error("a=2 bound");
  integerBoundChecks++;configs++;
}
console.log(JSON.stringify({configs,copies,blockChecks,integerBoundChecks,failures:0},null,2));
