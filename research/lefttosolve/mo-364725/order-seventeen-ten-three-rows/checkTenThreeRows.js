function check() {
  const comb=(n,k)=>{let a=[];function rec(x,i){if(x.length===k){a.push(x);return}for(let j=i;j<n;j++)rec([...x,j],j+1)}rec([],0);return a};
  // Every ordered family of three k-sets is covered up to relabeling:
  // relabel new symbols at their first occurrence consecutively.
  function families(k){let out=[];function rec(xs,n){if(xs.length===3){out.push(xs);return}for(const a of comb(n+k,k)){const fresh=a.filter(i=>i>=n);if(fresh.some((x,i)=>x!==n+i))continue;rec([...xs,a],n+fresh.length)}}rec([],0);return out}
  const triples=families(3),pairs=families(2);
  let distinct=0, relevant=0, profiles={}, feasible=0, residual=0;
  for(const ts of triples)for(const es of pairs){
    if(new Set(ts.map((t,i)=>t+'|'+es[i])).size!==3)continue;
    distinct++;
    let C=new Map();
    for(let i=0;i<3;i++)for(const p of comb(3,2).map(a=>a.map(j=>ts[i][j]))){
      let k=p+'|'+es[i];let c=C.get(k)||{p,e:es[i],m:0};c.m++;C.set(k,c);
    }
    let B=C.size;if(B<6||B>8)continue;relevant++;
    let req=new Set(),opts=[];
    for(const c of C.values()){
      const a=c.e.map(x=>c.p+'|'+x);
      if(c.m===1)a.forEach(x=>req.add(x));else if(c.m===2)opts.push(a);
    }
    function rec(i,R){
      if(R.size>10)return;
      if(i<opts.length){for(const x of opts[i])rec(i+1,new Set([...R,x]));return}
      feasible++;let k=B+':'+R.size;profiles[k]=(profiles[k]||0)+1;
      const J=new Set(ts.flat());
      if(B!==6||R.size!==9||J.size!==4||new Set(es.map(x=>x.join(','))).size!==1)throw Error('unexpected feasible profile');
      // An index outside J needs four additional rows; an outside label
      // needs two. Thus I=J and both labels are complete. The two
      // distinct dangling rows required by nonsingularity exceed one slot.
      if(R.size+4<=10||R.size+2<=10)residual++;
    }
    rec(0,req);
  }
  if(residual!==0)throw Error('unexcluded profile');
  return {tripleFamilies:triples.length,pairFamilies:pairs.length,distinct,relevant,feasible,profiles,residual};
}
console.log(JSON.stringify(check(),null,2));
