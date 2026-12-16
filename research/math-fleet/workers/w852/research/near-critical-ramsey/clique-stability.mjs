// Check the constructive stability bound with exact integer comparisons.
// Inputs are asymmetric field matrices, including every possible diagonal.
function replay(q,n,total,exhaustive) {
  const add=(a,b)=>q===4?a^b:(a+b)%q;
  const neg=a=>q===4?a:(q-a)%q;
  const mult=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>
    q===4?[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]][a][b]:a*b%q));
  const inv=mult.map(row=>row.indexOf(1));
  function rank(M) {
    const A=M.slice();let r=0;
    for(let c=0;c<n && r<n;c++) {
      let pivot=r;while(pivot<n&&A[pivot*n+c]===0)pivot++;
      if(pivot===n)continue;
      for(let j=c;j<n;j++)[A[r*n+j],A[pivot*n+j]]=[A[pivot*n+j],A[r*n+j]];
      const unit=inv[A[r*n+c]];
      for(let i=r+1;i<n;i++){
        const factor=neg(mult[A[i*n+c]][unit]);
        if(factor===0)continue;
        for(let j=c;j<n;j++)A[i*n+j]=add(A[i*n+j],mult[factor][A[r*n+j]]);
      }
      r++;
    }
    return r;
  }
  function support(M,old,graph) {
    let bit=1,obit=1,mask=0;
    for(let u=0;u<n;u++)for(let v=u+1;v<n;v++) {
      const target=v<old?Number(Boolean(graph&obit)):u>=old?1:0;
      if(v<old)obit<<=1;
      if(M[u*n+v]!==target||M[v*n+u]!==target)mask|=bit;
      bit<<=1;
    }
    return mask;
  }
  function pop(x){let z=0;while(x){x&=x-1;z++;}return z;}
  let seed=0x36cf419a,kept=0,erased=0,comparisons=0,changed=0,maxRatio=[0,1],maxCase=null;
  const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
  for(let a=0;a<total;a++){
    let value=a;
    const M=Array.from({length:n*n},()=>{
      if(!exhaustive)return Math.floor(next()/4294967296*q);
      const v=value%q;value=Math.floor(value/q);return v;
    });
    const beforeRank=rank(M);
    for(let m=2;m<=n;m++) {
      const old=n-m,degrees=new Uint8Array(n),good=[];
      let c=0;
      for(let u=old;u<n;u++) {
        for(let v=0;v<old;v++)if(M[u*n+v]||M[v*n+u]){degrees[u]++;c++;}
        for(let v=u+1;v<n;v++)if(M[u*n+v]===1&&M[v*n+u]===1)good.push([u,v]);
      }
      const h=good.length,erase=2*h*h<=c*c,N=Array(n*n).fill(0);
      let u,v;
      if(erase)erased++;
      else {
        kept++;
        [u,v]=good.reduce((best,p)=>degrees[p[0]]*degrees[p[1]]<degrees[best[0]]*degrees[best[1]]?p:best);
        if(2*h*degrees[u]*degrees[v]>c*c)throw Error('averaging');
        for(let x=old;x<n;x++)for(let y=old;y<n;y++)N[x*n+y]=1;
      }
      for(let x=0;x<old;x++)for(let y=0;y<old;y++)
        N[x*n+y]=erase?M[x*n+y]:add(M[x*n+y],neg(mult[M[x*n+v]][M[u*n+y]]));
      if(rank(N)>beforeRank)throw Error('rank increase');
      const oldMasks=1<<(old*(old-1)/2);
      for(let g=0;g<oldMasks;g++) {
        const prev=support(M,old,g),now=support(N,old,g);
        const diff=pop(prev^now),gain=pop(prev)-pop(now);
        if(gain<0||(!gain&&diff)||((diff>3*gain)&&(diff-3*gain)**2>8*gain**2))
          throw Error('stability violated');
        if(gain&&diff*maxRatio[1]>maxRatio[0]*gain){maxRatio=[diff,gain];maxCase={matrix:a,old,g,erase,h,c};}
        comparisons++;if(diff)changed++;
      }
    }
  }
  return {field:q,order:n,matrices:total,exhaustive,kept,erased,comparisons,changed,maxRatio,maxCase};
}
const tests=[[2,4,2**16,true],[3,3,3**9,true],[4,3,4**9,true],[5,3,5**9,true],
  [2,6,12000,false],[3,6,12000,false],[4,6,12000,false],[7,6,12000,false]];
function incidentAudit(maxOrder) {
  let cases=0,hit=0,maximum=[0,1],example=null;
  for(let m=2;m<=maxOrder;m++){
    const b=m*(m-1)/2;
    for(let i=0;i<=b;i++){
      const h=b-i;
      for(let c=0;c<=2*b+m;c++){
        const delta=c+Math.min(i,h);
        let lower=Math.max(0,c-h);
        if(h>0)lower=Math.max(lower,i+c-Math.floor(c*c/(2*h)));
        if((lower===0&&delta!==0)||(delta>2*lower&&(delta-2*lower)**2>2*lower**2))
          throw Error('single-clique discrepancy bound');
        if(lower>0) {
          hit++;
          if(delta*maximum[1]>maximum[0]*lower){maximum=[delta,lower];example={m,b,i,h,c};}
        }
        cases++;
      }
    }
  }
  const sharp=[];
  for(const m of [4,8,16,32,64,128,256,512,1024]){
    const b=m*(m-1)/2;
    let c=Math.ceil(Math.sqrt(2)*b);
    while(c*c<2*b*b)c++;
    while((c-1)*(c-1)>=2*b*b)c--;
    sharp.push({m,good:b,c,changed:b+c,gain:c-b});
  }
  return {maxOrder,cases,positiveLower:hit,maximum,example,oneStepSharpness:sharp};
}
console.log(JSON.stringify({matrixTests:tests.map(a=>replay(...a)),incident:incidentAudit(50)},null,2));
