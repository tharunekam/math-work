function independentAffineAudit(){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const norm=q=>{let g=q.reduce(gcd,0);if(!g)return null;if(q.find(x=>x)!==Math.abs(q.find(x=>x)))g=-g;return q.map(x=>x/g)};
 const valid=q=>q&&q[0]>0&&q[0]*q[2]>q[1]*q[1];
 const value=(q,x,y)=>q[0]*x*x+2*q[1]*x*y+q[2]*y*y;
 const out=[];let seed=661;
 function next(n){seed=(seed*1664525+1013904223)%4294967296;return seed%n}
 for(let W=3;W<=5;W++){
  const D=[];for(let y=-(W-1);y<W;y++)for(let x=-(W-1);x<W;x++)if(y>0||y===0&&x>0)D.push([x,y]);
  const Q=new Map(), L=new Map();
  const add=q=>{q=norm(q);if(valid(q))Q.set(q.join(),q)};
  add([1,0,1]);
  for(let i=0;i<D.length;i++)for(let j=i+1;j<D.length;j++){
    const [x,y]=D[i],[z,w]=D[j];
    // Equation in a/(a+c), b/(a+c) after trace normalization.
    let A=x*x-z*z-y*y+w*w,B=2*(x*y-z*w),C=w*w-y*y;
    let l=norm([A,B,C]);if(!l)throw Error("identical features");L.set(l.join(),l);
    if(x*w-y*z)add([w*w+y*y,-z*w-x*y,z*z+x*x]);
  }
  let lines=[...L.values()];
  for(let i=0;i<lines.length;i++)for(let j=i+1;j<lines.length;j++){
    const [A,B,C]=lines[i],[E,F,G]=lines[j];let t=A*F-B*E;
    if(t){let a=C*F-B*G,b=A*G-C*E;add([a,b,t-a])}
  }
  const forms=[...Q.values()].map(q=>({q,v:D.map(([x,y])=>value(q,x,y)),sq:Number.isInteger(Math.sqrt(q[0]*q[2]-q[1]*q[1]))}));
  const grid=Array.from({length:W*W},(_,i)=>[i%W,Math.floor(i/W)]), idx=new Map(D.map((p,i)=>[p.join(),i]));
  const classes=new Map(),strata={};let pairs=0;
  function audit(A,B){
    let seen=new Set();for(const [a,b]of A)for(const [c,d]of B){pairs++;let x=c-a,y=d-b;if(y<0||y===0&&x<0){x=-x;y=-y}if(!x&&!y)throw Error("overlap");seen.add(idx.get([x,y].join()))}
    const I=[...seen].sort((a,b)=>a-b),k=A.length+":"+I.join();
    let best=classes.get(k);if(!best){
      const base=new Set(I.map(i=>value([1,0,1],...D[i]))).size;let all=base,sq=base;
      for(let f of forms){let K=new Set(I.map(i=>f.v[i])).size;if(K<all)all=K;if(f.sq&&K<sq)sq=K}
      best={base,all,sq};classes.set(k,best)
    }
    let n=A.length,r=strata[n]??={masks:0,better:0,better_square:0,identity_min:Infinity,all_min:Infinity,square_min:Infinity};
    r.masks++;r.better+=+(best.all<best.base);r.better_square+=+(best.sq<best.base);r.identity_min=Math.min(r.identity_min,best.base);r.all_min=Math.min(r.all_min,best.all);r.square_min=Math.min(r.square_min,best.sq)
  }
  function split(p){let m=p.length,n=m/2;for(let b=1;b<2**m;b+=2){let A=[],B=[];for(let i=0;i<m;i++)(b&(1<<i)?A:B).push(p[i]);if(A.length===n)audit(A,B)}}
  if(W===3)for(let h=0;h<9;h++)split(grid.filter((_,i)=>i!==h));
  if(W===4)split(grid);
  if(W===5){for(let n of [8,10,12])for(let j=0;j<48;j++){let p=grid.slice();for(let i=p.length-1;i>0;i--){let z=next(i+1);[p[i],p[z]]=[p[z],p[i]]}audit(p.slice(0,n),p.slice(n,2*n))}
    for(let h=0;h<25;h++){let p=grid.filter((_,i)=>i!==h);let A=p.filter(([x,y])=>(x+y)%2===0),B=p.filter(([x,y])=>(x+y)%2===1);if(A.length===B.length)audit(A,B)}
  }
  out.push({W,forms:forms.length,square_det_forms:forms.filter(f=>f.sq).length,hyperplanes:L.size,distinct_masks:classes.size,pairs,strata});
 }return out;
}
console.log(JSON.stringify(independentAffineAudit(),null,2));
