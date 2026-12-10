// Exact finite regression for the prime-order Gram rigidity theorem.
// Run with node verify.mjs; proof is universal, computation is regression only.
function verify() {
  const assert=(c,m)=>{if(!c)throw Error(m)};
  const counts={labeledGraphs:0,regularGraphs:0,cyclicGram:0,cyclicGramC4Free:0,shiftChecks:0,modularChecks:0,circulantGraphs:0,circulantC4Free:0,highDegreeCirculants:0};
  const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
  function check(rows,p,exhaustive) {
    const k=pop(rows[0]);
    if(!rows.every(x=>pop(x)===k))return;
    if(exhaustive)counts.regularGraphs++;
    const gram=Array.from({length:p},(_,i)=>Array.from({length:p},(_,j)=>pop(rows[i]&rows[j])));
    let cyclic=true,free=true;
    for(let i=0;i<p;i++)for(let j=0;j<p;j++){
      if(gram[i][j]!==gram[0][(j-i+p)%p])cyclic=false;
      if(i!==j&&gram[i][j]>1)free=false;
    }
    if(!cyclic)return;
    if(exhaustive){counts.cyclicGram++;if(free)counts.cyclicGramC4Free++;}
    for(let i=0;i<p;i++)for(let j=0;j<p;j++){
      assert(((rows[i]>>j)&1)===((rows[(i+1)%p]>>((j+1)%p))&1),"shift invariance");
      counts.shiftChecks++;
    }
    const B=Array.from({length:p},(_,i)=>Array.from({length:p},(_,j)=>(((rows[i]>>j)&1)-(i===j?k:0)+p)%p));
    let M=Array.from({length:p},(_,i)=>Array.from({length:p},(_,j)=>Number(i===j)));
    const mul=(X,Y)=>X.map((row,i)=>row.map((_,j)=>row.reduce((s,v,t)=>s+v*Y[t][j],0)%p));
    let X=B,e=p;
    while(e){if(e%2)M=mul(M,X);e=Math.floor(e/2);if(e)X=mul(X,X)}
    assert(M.every(row=>row.every(v=>v===0)),"mod p nilpotence");counts.modularChecks++;
    if(free)assert(k<=2,"C4-free cyclic Gram");
  }
  for(const p of [3,5,7]){
    const edges=[];for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)edges.push([i,j]);
    const rows=Array(p).fill(0);
    // Gray order visits every labeled graph with just one edge change.
    let prev=0;
    for(let t=0;t<2**edges.length;t++){
      const g=t^(t>>1);
      if(t){const b=31-Math.clz32(g^prev),[i,j]=edges[b];rows[i]^=1<<j;rows[j]^=1<<i;}
      prev=g;counts.labeledGraphs++;check(rows,p,true);
    }
  }
  for(const p of [11,13,17,19,23]){
    for(let m=0;m<2**((p-1)/2);m++){
      const ds=[];for(let a=1;a<=(p-1)/2;a++)if(m&(1<<(a-1)))ds.push(a,p-a);
      const rows=Array.from({length:p},(_,i)=>ds.reduce((r,a)=>r|(1<<((i+a)%p)),0));
      counts.circulantGraphs++;if(ds.length>=4){counts.highDegreeCirculants++;const a=ds[0],b=ds[2];const v=[0,a,(a+b)%p,b];assert(new Set(v).size===4,"distinct square vertices");assert(v.every((x,i)=>(rows[x]>>v[(i+1)%4])&1),"square edges");}else counts.circulantC4Free++;
      // Exact matrix check on all smaller cases and a deterministic sample of larger cases.
      if(p<=13||m%31===0)check(rows,p,false);
    }
  }
  return counts;
}
console.log(JSON.stringify(verify(),null,2));
