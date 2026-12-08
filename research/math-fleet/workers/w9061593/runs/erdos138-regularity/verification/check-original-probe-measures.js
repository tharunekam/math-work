'use strict';

function testFixedProbes() {
  let fixtures=0, directions=0, tupleChecks=0, marginalChecks=0;
  let actualPoorPairEntries=0, nonzeroLeft=0, positiveBadMoments=0, visibleChecks=0;
  const sum=xs=>xs.reduce((a,b)=>a+b,0n);
  const require=(ok,msg)=>{if(!ok)throw Error(msg);};
  function tuples(alphabet,n,fn,u=[]) {
    if(u.length===n){fn(u);return;}
    for(const x of alphabet){u.push(x);tuples(alphabet,n,fn,u);u.pop();}
  }
  for(const [p,blocks,thin] of [[2,false,false],[3,false,true],[3,true,false],[5,true,true]]) {
    const P=BigInt(p), n=P*P, K=Array.from({length:p*p},(_,i)=>i);
    const add=(a,b)=>((Math.floor(a/p)+Math.floor(b/p))%p)*p+(a%p+b%p)%p;
    const dom=(x,y,z)=> (!blocks || (x<Math.ceil(p/2))===(y<Math.ceil(p/2))) &&
       (!thin || (x+2*y+z+1)%p!==0);
    const f=(x,y,z)=>((1+(blocks && x>=Math.ceil(p/2)?1:0))*(2*z+1)*x*y+3*x+z)%p;
    for(let hx=0;hx<p;hx++)for(let hy=0;hy<p;hy++) {
      const M=K.map(()=>0n);
      for(let z=0;z<p;z++)for(let x=0;x<p;x++)for(let y=0;y<p;y++) {
        const x1=(x+hx)%p,y1=(y+hy)%p;
        if(!dom(x,y,z)||!dom(x1,y,z)||!dom(x,y1,z)||!dom(x1,y1,z))continue;
        const v=((f(x1,y1,z)-f(x1,y,z)-f(x,y1,z)+f(x,y,z))%p+p)%p;
        M[z*p+v]++;
      }
      if(sum(M)===0n)continue;
      const Q=K.map(()=>0n);
      for(const i of K)for(const j of K)Q[add(i,j)]+=M[i]*M[j];
      const energy=sum(Q.map(v=>v*v));
      const L=M.map(v=>16n*P**3n*n**3n*v>=energy?v:0n), V=M.map(v=>v*v);
      const visible=sum(K.map(i=>sum(K.map(j=>L[i]*V[j]*Q[add(i,j)]))));
      require(32n*P**3n*n**3n*visible>=energy**2n,'visible-neighborhood threshold');
      visibleChecks++;
      const positions=K.filter(i=>L[i]>0n), xs=K.filter(i=>V[i]>0n);
      nonzeroLeft+=positions.length;
      const kernel=(i,x)=>Q[add(i,x)];
      const pair=xs.flatMap(x=>xs.map(y=>({x,y,joint:sum(positions.map(i=>L[i]*kernel(i,x)*kernel(i,y)))})));
      const levels=[...new Set(pair.map(q=>q.joint.toString()))].map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0);
      const level=levels[Math.floor(levels.length/2)], poor=pair.filter(q=>q.joint<level);
      actualPoorPairEntries+=poor.length;
      const t=p===5?2:3, marg=new Map();
      let first=0n, second=0n;
      tuples(positions,t,u=>{
        const prob=u.reduce((w,i)=>w*L[i],1n);
        const hit=new Map(xs.map(x=>[x,u.reduce((v,i)=>v*kernel(i,x),1n)]));
        const b=sum(xs.map(x=>V[x]*hit.get(x)));
        const U=sum(poor.map(q=>V[q.x]*V[q.y]*hit.get(q.x)*hit.get(q.y)));
        first+=prob*b;second+=prob*U;
        const a=u.map(id=>Math.floor(id/p)).join(',');
        marg.set(a,(marg.get(a)||0n)+prob);
        tupleChecks++;
      });
      const moment=sum(xs.map(x=>V[x]*sum(positions.map(i=>L[i]*kernel(i,x)))**BigInt(t)));
      const bm=sum(poor.map(q=>V[q.x]*V[q.y]*q.joint**BigInt(t)));
      require(first===moment && second===bm,'exact common-probe moment');
      if(second>0n)positiveBadMoments++;
      tuples(Array.from({length:p},(_,i)=>i),t,a=>{
        const expected=a.reduce((v,z)=>v*sum(L.slice(z*p,z*p+p)),1n);
        require(expected===(marg.get(a.join(','))||0n),'physical marginal product');
        marginalChecks++;
      });
      directions++;
    }
    fixtures++;
  }
  return {fixtures,directions,visibleChecks,positiveLeftAtoms:nonzeroLeft,tupleChecks,
     actualPoorPairEntries,positiveBadMoments,marginalChecks};
}
const result=testFixedProbes();
process.stdout.write(JSON.stringify(result,null,2)+"\n");
