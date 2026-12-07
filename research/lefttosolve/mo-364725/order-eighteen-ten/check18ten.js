function check(){
 const comb=(n,k)=>{let a=[];function rec(x,i){if(x.length===k){a.push(x);return}for(let j=i;j<n;j++)rec([...x,j],j+1)}rec([],0);return a};
 function families(k,t){let out=[];function rec(xs,n){if(xs.length===t){out.push(xs);return}for(const a of comb(n+k,k)){const fresh=a.filter(i=>i>=n);if(fresh.some((x,i)=>x!==n+i))continue;rec([...xs,a],n+fresh.length)}}rec([],0);return out}
 const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
 const same={normalized:0,distinct:0,atLeastFiveIndices:0,sevenOrFewerPairs:0};
 for(const ts of families(3,4)){same.normalized++;if(new Set(ts.map(a=>a.join())).size!==4)continue;same.distinct++;if(new Set(ts.flat()).size<5)continue;same.atLeastFiveIndices++;if(new Set(ts.flatMap(pairs).map(a=>a.join())).size<=7)same.sevenOrFewerPairs++}
 if(same.sevenOrFewerPairs)throw Error("same-type bound");
 const T=[[0,1],[0,2],[1,2]],E=[[0,1],[0,2],[1,2]],Q=[[0,1],[0,3],[1,3]],high={families:0,rowSubsets:0,columnDegreePassing:0,endpointChoices:0,rowDegreePassing:0};
 for(const extra of T.slice(1))for(let omit1=0;omit1<3;omit1++)for(let omit2=0;omit2<3;omit2++){
  high.families++;
  const B=[...Q.map(p=>({p,e:E[0],m:p.join()==="0,1"?2:1})),{p:extra,e:E[0],m:1},...T.filter((_,i)=>i!==omit1).map(p=>({p,e:E[1],m:1})),...T.filter((_,i)=>i!==omit2).map(p=>({p,e:E[2],m:1}))];
  const R=new Map();
  for(const c of B)for(const x of c.e){const k=c.p+"|"+x;if(!R.has(k))R.set(k,{p:c.p,x,b:0});R.get(k).b++}
  const arr=[...R.values()];
  for(const inds of comb(arr.length,10)){
   high.rowSubsets++;
   const rs=inds.map(i=>arr[i]);
   if(B.some(c=>c.m+c.e.filter(x=>rs.some(r=>r.p.join()===c.p.join()&&r.x===x)).length<3))continue;
   high.columnDegreePassing++;
   for(let m=0;m<81;m++){
    const N=new Set();let z=m;
    for(let i=0;i<4;i++){const omit=z%3;z=Math.floor(z/3);for(let x=0;x<3;x++)if(x!==omit)N.add(i+"|"+x)}
    high.endpointChoices++;
    if(rs.some(r=>r.b+r.p.filter(i=>N.has(i+"|"+r.x)).length<3))continue;
    high.rowDegreePassing++;
   }
  }
 }
 if(high.rowDegreePassing)throw Error("high family survived");
 return {same,high};
}
console.log(JSON.stringify(check(),null,2));
