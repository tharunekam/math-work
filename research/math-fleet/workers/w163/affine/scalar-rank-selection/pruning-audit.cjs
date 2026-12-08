function pruningAudit(){
  let seed=691931;const out={cases:0,isotropicRestrictions:0,vanishingChecks:0,quotientChecks:0,restrictedRanks:0,polarChecks:0,zeroQuotients:0};
  function check(x,msg){if(!x)throw Error(msg)}
  function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n}
  function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
  function pair(x,y){return parity((((x&0x5555)<<1)^((x&0xaaaa)>>1))&y)}
  function rank(vs){let B=[],r=0;for(let x of vs){while(x){let i=31-Math.clz32(x);if(B[i])x^=B[i];else{B[i]=x;r++;break}}}return r}
  function span(B){let a=[0];for(let b of B)a=a.concat(a.map(x=>x^b));return a}
  function basis(S){let B=[];for(let s of S)if(rank(B.concat([s]))>B.length)B.push(s);return B}
  for(let m=4;m<=8;m++)for(let h of [2,4,6])for(let t=0;t<20;t++){
    const M=Array.from({length:m},()=>Array(m).fill(0));
    for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)M[i][j]=M[j][i]=rng(1<<h);
    function F(x,y){let c=0;for(let i=0;i<m;i++)if(x>>i&1)for(let j=0;j<m;j++)if(y>>j&1)c^=M[i][j];return c}
    function scalar(l,x,y){return pair(l,F(x,y))}
    function formRank(l,B){return rank(B.map(x=>B.reduce((row,y,i)=>row^(scalar(l,x,y)<<i),0)))}
    const V=Array.from({length:m},(_,i)=>1<<i);
    let L=[];const target=rng(h+1);
    while(L.length<target){const l=rng(1<<h);if(rank(L.concat([l]))>L.length)L.push(l)}
    const LS=new Set(span(L));let W=V.slice(),cost=0;
    for(let l of L){
      const r=formRank(l,W),r0=formRank(l,V);cost+=r0/2;check(r%2===0&&r<=r0,"restricted alternating rank");
      let H=[];for(let w of span(W)){if(rank(H.concat([w]))===H.length)continue;if(H.every(x=>scalar(l,x,w)===0))H.push(w)}
      check(H.length===W.length-r/2,"maximal isotropic dimension");W=H;out.isotropicRestrictions++;
    }
    const c=m-W.length;check(c<=cost,"pruning budget");
    const E=Array.from({length:1<<h},(_,i)=>i);
    const LP=E.filter(e=>L.every(l=>pair(e,l)===0));const K=LP.filter(e=>LS.has(e));
    const KB=basis(K);let T=KB.slice();for(let e of LP)if(rank(T.concat([e]))>T.length)T.push(e);
    const Q=T.slice(KB.length);check(Q.length===h-L.length-KB.length,"quotient dimension");
    check(Q.length%2===0,"quotient parity");if(!Q.length)out.zeroQuotients++;
    const qp=Q.map(x=>Q.reduce((z,y,i)=>z^(pair(x,y)<<i),0));check(rank(qp)===Q.length,"quotient nondegenerate");
    for(let k of K)for(let e of LP){check(pair(k,e)===0,"radical");out.quotientChecks++}
    let values=[];
    for(let x of span(W))for(let y of W){
      const f=F(x,y);check(LP.includes(f),"image in orthogonal complement");values.push(f);out.vanishingChecks++;
    }
    values=[...new Set(values)];
    function liftQ(e){let pts=span(T);let n=pts.indexOf(e);check(n>=0,"quotient representative");return span(Q)[n>>KB.length]}
    for(let a of values)for(let b of values){check(pair(a,b)===pair(liftQ(a),liftQ(b)),"polar factors");out.polarChecks++}
    for(let l of LP)if(!K.includes(l)){
      check(!LS.has(l),"nonzero quotient scalar outside L");
      check(formRank(l,W)>=formRank(l,V)-2*c,"rank loss");out.restrictedRanks++;
      for(let k of KB)check(formRank(l^k,W)===formRank(l,W),"representative independent");
    }
    out.cases++;
  }
  return out
}
console.log(JSON.stringify(pruningAudit()));
