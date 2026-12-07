function run() {
  let cases=0,zeroSquare=0,maxQ=0;
  for (let Acount=1;Acount<=3;Acount++) for(let Bcount=1;Bcount<=3;Bcount++) {
    for(let mask=0;mask<(1<<(Acount*Bcount));mask++) {
      const edge=(i,j)=>(mask>>(i*Bcount+j))&1;
      for(let seed=0;seed<7;seed++){
        const p=Array.from({length:Acount},(_,i)=>1+(i*i+seed*i+2*seed)%4);
        const q=Array.from({length:Bcount},(_,j)=>1+(j*j+seed*j+3*seed)%5);
        const sum=a=>a.reduce((x,y)=>x+y,0),A=sum(p);
        const U=p.map((_,i)=>sum(q.map((v,j)=>v*edge(i,j))));
        const V=q.map((_,j)=>sum(p.map((v,i)=>v*(1-edge(i,j)))));
        const W=sum(q.map((v,j)=>v*V[j]*(A-V[j])));
        let Q=0,directMaximum=0,orderedSquares=0;
        for(let i=0;i<Acount;i++) for(let k=i+1;k<Acount;k++){
          let u=0,v=0;
          for(let j=0;j<Bcount;j++){u+=q[j]*edge(i,j)*(1-edge(k,j));v+=q[j]*edge(k,j)*(1-edge(i,j));}
          orderedSquares+=p[i]*p[k]*u*v;
          for(let j=0;j<Bcount;j++) for(let l=j+1;l<Bcount;l++){
            if(edge(i,j)===edge(k,l)&&edge(i,l)===edge(k,j)&&edge(i,j)!==edge(i,l)) Q+=p[i]*p[k]*q[j]*q[l];
          }
          directMaximum=Math.max(directMaximum,u,v);
        }
        if(Q!==orderedSquares)throw Error("square identity");
        for(let t=1;t<=6;t++){
          const Z=sum(p.map((v,i)=>v*Math.max(t-U[i],0)));
          const E=sum(p.map((v,i)=>v*Math.max(U[i]-t,0)));
          const ZB=sum(q.map((v,j)=>v*Math.max(t-V[j],0)));
          const varRaw=sum(p.map((v,i)=>v*(t-U[i])**2));
          if(W<A*(t*t-ZB)-t*Z+t*E)throw Error("outgoing overflow moment");
          if(8*A*A*Q+2*A*A*(A*varRaw-(Z-E)**2)<4*W*W)throw Error("square Jensen");
          cases++; if(!Q)zeroSquare++; maxQ=Math.max(maxQ,Q);
        }
      }
    }
  }
  return {cases,zeroSquare,maxQ};
}
console.log(JSON.stringify(run(),null,2));
