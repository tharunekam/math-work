"use strict";
function replay(){
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k};
  const stats={tables:0,partitions:0,balanced_group_outcomes:0,matching_tests:0,matching_outcomes:0,actual_graphs:0,actual_replacements:0,positive_surplus_vacancy:0,ratio_partition_tests:0,ratio_matching_tests:0};
  function table(a,w,ratio=false,actual=null){
    const n=a.length,N=1<<n,A=a.reduce((s,x)=>s+x,0),K=w.flat().reduce((s,x)=>s+x,0)/2;
    let vals=Array.from({length:N},(_,s)=>{let z=0;for(let i=0;i<n;i++)if(s>>i&1){z+=a[i];for(let j=0;j<i;j++)if(s>>j&1)z-=w[i][j]}return z});
    if(actual)for(let s=0;s<N;s++){check(vals[s]===actual[s],"literal replacement");stats.actual_replacements++}
    const B=Math.max(...vals);
    stats.tables++;
    function testPartition(g,c){
      if(c<2)return;
      let I=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(g[i]===g[j])I+=w[i][j];
      const h=c%2?c:c-1,k=Math.floor(c/2);
      let total=0,count=0;
      for(let u=0;u<(1<<c);u++)if(pop(u)===k||pop(u)===c-k){
        let s=0;for(let i=0;i<n;i++)if(u>>g[i]&1)s|=1<<i;
        total+=vals[s];count++;stats.balanced_group_outcomes++;
      }
      check(4*h*total===count*(h*(2*A-K)+K-(h+1)*I),"group identity");
      check(h*(4*B-2*A+K)>=K-(h+1)*I,"group debt");
      if(ratio){check(h*(4*B-A)>=K-(h+1)*I,"ratio group debt");stats.ratio_partition_tests++}
      stats.partitions++;
    }
    function parts(g,c){if(g.length===n){testPartition(g,c);return}for(let x=0;x<=c;x++)parts([...g,x],Math.max(c,x+1))}
    parts([0],1);
    function matchings(left,pairs,singles){
      if(!left.length){
        let M=pairs.reduce((s,[i,j])=>s+w[i][j],0),count=0,total=0;
        for(let u=0;u<(1<<(pairs.length+singles.length));u++){
          let s=0;pairs.forEach(([i,j],k)=>{s|=1<<((u>>k&1)?i:j)});singles.forEach((i,k)=>{if(u>>(k+pairs.length)&1)s|=1<<i});
          total+=vals[s];count++;stats.matching_outcomes++;
        }
        check(4*total===count*(2*A-K+M),"matching expectation");
        check(4*B-2*A+K>=M,"matching debt");stats.matching_tests++;
        if(ratio){check(4*B-A>=M,"ratio matching debt");stats.ratio_matching_tests++}
        return;
      }
      let i=left[0],rest=left.slice(1);matchings(rest,pairs,[...singles,i]);
      rest.forEach((j,k)=>matchings(rest.filter((_,l)=>k!==l),[...pairs,[i,j]],singles));
    }
    matchings(Array.from({length:n},(_,i)=>i),[],[]);
  }
  let seed=1234567;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  for(let m=0;m<729;m++){
    let n=4,w=Array.from({length:n},()=>Array(n).fill(0)),x=m;
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){w[i][j]=w[j][i]=x%3;x=Math.floor(x/3)}
    table([2,-1,3,0],w);
  }
  for(let n=3;n<=7;n++)for(let t=0;t<20;t++){
    let a=Array.from({length:n},()=>rand()%13-6),w=Array.from({length:n},()=>Array(n).fill(0));
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)w[i][j]=w[j][i]=rand()%9;
    table(a,w);
  }
  function cube(n){
    const edges=[],idx=new Map(),faces=[];
    for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)){idx.set(i+":"+x,edges.length);edges.push([i,x])}
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)&&!(x>>j&1)){
      faces.push([i,j,[idx.get(i+":"+x),idx.get(i+":"+(x|(1<<j))),idx.get(j+":"+x),idx.get(j+":"+(x|(1<<i)))]])
    }
    function measure(mask){
      let a=Array(n).fill(-(1<<(n-2))),w=Array.from({length:n},()=>Array(n).fill(0));
      edges.forEach(([i],e)=>{if(mask>>BigInt(e)&1n)a[i]++});
      for(let [i,j,ee] of faces){let v=ee.reduce((s,e)=>s+Number(mask>>BigInt(e)&1n),0);if(v===4)return null;if(v===0){w[i][j]++;w[j][i]++}}
      return {a,w};
    }
    function run(mask){
      let q=measure(mask);if(!q)return;
      stats.actual_graphs++;
      let A=q.a.reduce((s,x)=>s+x,0),K=q.w.flat().reduce((s,x)=>s+x,0)/2;
      let ratio=A>0&&K>0,ae=ratio?K:1,we=ratio?A:1;
      if(ratio)stats.positive_surplus_vacancy++;
      const actual=[];
      for(let s=0;s<1<<n;s++){
        let g=0n;edges.forEach(([i,x],e)=>{if((s>>i&1)?(mask>>BigInt(e)&1n)!==0n:pop(x)%2===0)g|=1n<<BigInt(e)});
        let z=measure(g);check(z!==null,"square-free");
        actual.push(ae*z.a.reduce((s,x)=>s+x,0)-we*z.w.flat().reduce((s,x)=>s+x,0)/2);
      }
      table(q.a.map(x=>x*ae),q.w.map(row=>row.map(x=>x*we)),ratio,actual);
    }
    if(n===3){for(let x=0;x<1<<edges.length;x++)run(BigInt(x))}
    else {
      for(let t=0;t<24;t++){
        let order=edges.map((_,i)=>i);
        for(let i=order.length-1;i>0;i--){let j=rand()%(i+1);[order[i],order[j]]=[order[j],order[i]]}
        let g=0n;for(let e of order){let h=g|1n<<BigInt(e);if(measure(h))g=h}run(g);
      }
      if(n===5)run(0xb6df79ef7a97e95cbff4n);
    }
  }
  cube(3);cube(4);cube(5);
  return stats;
}
console.log(JSON.stringify(replay(),null,2));
