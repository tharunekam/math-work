"use strict";
let seed=0x711d15c;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
const out={families:0,triples:0,rowDisplacements:0,missingPairs:0,collisionClasses:0,fourBlockChecks:0,largeTTriples:0,largeTConstantChecks:0,sharpFourBlockChecks:0,negativeControls:0,failures:0};
function check(ok,msg){if(!ok)throw Error(msg);}
function tri(rows,n,i){
 const s=[0,1,2].map(j=>[...new Set(rows.flatMap(r=>r.blocks[i+j]))]);
 const [A,B,C]=s,[a,b,c]=s.map(x=>x.length),t=rows.length;
 const l=new Set(),r=new Set(),outer=[];
 let displacement=0,M=0;
 for(const row of rows){
  const [X,Y,Z]=row.blocks.slice(i,i+3),x=X.at(-1),y=Y[0],v=Y.at(-1),z=Z[0];
  check(y-x===row.d&&z-v===row.d,"consecutive");
  l.add(x+","+y);r.add(v+","+z);
  displacement+=v-y;
  if(v>y){M++;check(3*(v-y)>=n+1,"minimum multi displacement");}
  else{check(x+z===2*y,"midpoint");outer.push([x,z]);}
  out.rowDisplacements++;
 }
 const L=a*b-t,R=b*c-t,mu=B.reduce((x,y)=>x+y,0);
 check(l.size===t&&r.size===t&&L>=0&&R>=0,"injective cuts");
 let lhs=0,rhs=0,lc=0,rc=0;
 for(const x of A)for(const y of B)if(!l.has(x+","+y)){lhs+=b*y-mu;lc++;}
 for(const v of B)for(const z of C)if(!r.has(v+","+z)){rhs+=b*v-mu;rc++;}
 check(lc===L&&rc===R&&lhs-rhs===b*displacement,"centered displacement identity");
 check(displacement<=Math.max(L,R)*(n-1)&&M*(n+1)<=3*Math.max(L,R)*(n-1),"displacement bound");
 out.missingPairs+=lc+rc;
 const sums=new Map(),diffs=new Map(),chosen=new Map(),distinct=new Set();
 function inc(m,x){m.set(x,(m.get(x)||0)+1);}
 for(const x of A)for(const z of C){inc(sums,x+z);inc(diffs,z-x);}
 for(const [x,z] of outer){inc(chosen,x+z);distinct.add(z-x);}
 const pairs=m=>[...m.values()].reduce((a,x)=>a+x*(x-1)/2,0);
 const u=outer.length;
 check(distinct.size===u&&chosen.size<=b,"single row labels");
 check(pairs(sums)===pairs(diffs),"collision bijection");
 check([...diffs.values()].every(x=>x<=Math.min(a,c)),"difference cap");
 check(2*b*pairs(chosen)>=u*u-b*u,"Cauchy");
 check(2*pairs(diffs)<=Math.min(a,c)*(a*c-u),"excess capacity");
 check(u<=a*c&&u*u<=b*u+b*Math.min(a,c)*(a*c-u),"collision bound");
 out.collisionClasses+=sums.size+diffs.size;out.triples++;
 if(t>=1600){
  check(s.some(x=>400*x.length*x.length>441*t),"near-square exclusion");
  out.largeTTriples++;
 }
 return s.map(x=>x.length);
}
function make(n,periods,K,offset){
 return periods.map(d=>{
  const phase=rng(d),blocks=Array.from({length:K},(_,i)=>{
   const l=offset+i*n,first=l+((phase-l)%d+d)%d,arr=[];
   for(let x=first;x<l+n;x+=d)arr.push(x);return arr;
  });
  return {d,blocks};
 });
}
for(let rep=0;rep<360;rep++){
 const n=2+rng(55),t=1+rng(n),K=4+4*rng(3);
 const pool=Array.from({length:n},(_,i)=>i+1);
 for(let i=pool.length-1;i>0;i--){let j=rng(i+1);[pool[i],pool[j]]=[pool[j],pool[i]];}
 const rows=make(n,pool.slice(0,t),K,rng(1000000)-500000);
 for(let i=0;i+2<K;i++)tri(rows,n,i);
 for(let i=0;i<K;i+=4){
  const s=Array.from({length:4},(_,j)=>new Set(rows.flatMap(r=>r.blocks[i+j])).size);
  if(t>=1600)check(420*420*s.reduce((a,b)=>a+b,0)**2>=1681*1681*t,"four block");
  else check(s.reduce((a,b)=>a+b,0)**2>=16*t,"baseline");
  out.fourBlockChecks++;
 }
 out.families++;
}
// Actual row families in the range of the sharper four-block theorem.
for(let rep=0;rep<12;rep++){
 const n=320+rep*4,t=144+rep*2,K=4;
 const rows=make(n,Array.from({length:t},(_,j)=>n-j),K,rng(1000000)-500000);
 for(let i=0;i<2;i++)tri(rows,n,i);
 const s=Array.from({length:4},(_,j)=>new Set(rows.flatMap(r=>r.blocks[j])).size);
 const S=s.reduce((a,b)=>a+b,0);
 check(200n**2n*BigInt(S)**2n>=801n**2n*BigInt(t),"sharp four block");
 out.sharpFourBlockChecks++;out.fourBlockChecks++;out.families++;
}
// Separate arithmetic checks, not actual row families.
for(let rep=0;rep<2;rep++) {
 const t=1600+rep*400;
 check(4405n**2n*BigInt(t)>168000n**2n,"large t margin");
 out.largeTConstantChecks++;
}
// Exact rational constant checks for the deduction.
check(277**2-441*164===4405&&4405>4200,"constant margin");
// Deliberate false inequality: three equal occupancies t=a^2, zero defect,
// all singles would force the collision bound to fail for a>1.
check(40**4>40*1600+40*40*(1600-1600),"reject saturated triple");
out.negativeControls++;
// 43/40+40/43 > 401/200, square-root and product bounds.
check(43*43*200+40*40*200>401*43*40,"coordinate cap");
check(13*13*4000>43*125*125,"middle sum cap");
check(263**2*1000<1107*250**2&&401**2*1000<1107*400**2,"adjacent caps");
check(801**2*1000<1003*800**2,"outer product cap");
check(679**2-1107*324===102373&&43*1000000<480*102373,"sharp margin");
// Negative control: 1.1 is too small as an upper bound on the derived middle product.
check(263**2*10>11*250**2,"reject undersized middle cap");
out.negativeControls++;
console.log(JSON.stringify(out,null,2));
