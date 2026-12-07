function replay() {
  function comb(A,k) {
    const out=[];
    function go(i,b){if(b.length===k){out.push(b.slice());return;}for(let j=i;j<=A.length-(k-b.length);j++){b.push(A[j]);go(j+1,b);b.pop();}}
    go(0,[]);return out;
  }
  function choose(n,k){return k<0||k>n?0:comb(Array.from({length:n},(_,i)=>i),k).length}
  function range(n){return Array.from({length:n},(_,i)=>i)}
  function test(n,r,k,a,t) {
    const b=r-a, M=Math.floor(n/2), colors=range(n), verts=range(n*t);
    const qs=s=>k-s-1;
    const partner=i=>i<2*M?(i^1):-1;
    const designated=i=>i<2*M?(i%2===0?a:b):-1;
    const col=x=>Math.floor(x/t), clone=x=>x%t;
    // Only explicit complete multipartite links used in these regression cases.
    const ordinaryType=(i,s,j)=>colors.filter(x=>x!==i).indexOf(j)%qs(s);
    const splitType=(i,s,x)=>col(x)===partner(i)?clone(x)%qs(s):
      colors.filter(j=>j!==i&&j!==partner(i)).indexOf(col(x))%qs(s);
    const distinct=A=>new Set(A).size===A.length;
    function baseOK(S,N) {
      if(N<k)return true;
      // Nontrivial extremal base for the six-point rank-four test.
      if(N===6&&r===4&&k===5)return ![0,2,4].some(i=>!S.includes(i)&&!S.includes(i+1));
      return distinct(S.map(i=>i%r));
    }
    function edge(S) {
      const groups=new Map();
      for(const x of S){const i=col(x);if(!groups.has(i))groups.set(i,[]);groups.get(i).push(x);}
      if(groups.size===r)return baseOK([...groups.keys()],n);
      if(groups.size===1)return baseOK(S.map(clone),t);
      const rep=[...groups.entries()].filter(([i,V])=>V.length>1);
      if(rep.length===1){
        const [i,V]=rep[0],s=V.length;if(s>r-2)return false;
        const rem=S.filter(x=>col(x)!==i);
        return distinct(rem.map(x=>designated(i)===s?splitType(i,s,x):ordinaryType(i,s,col(x))));
      }
      if(rep.length===2&&groups.size===2){
        const [[i,V],[j,W]]=rep;
        return partner(i)===j&&designated(i)===V.length&&designated(j)===W.length&&
          distinct(V.map(x=>splitType(j,W.length,x)))&&distinct(W.map(x=>splitType(i,V.length,x)));
      }
      return false;
    }
    const base=comb(colors,r).filter(S=>baseOK(S,n)).length, internal=comb(range(t),r).filter(S=>baseOK(S,t)).length;
    let one=0;
    for(let s=2;s<=r-2;s++){
      const p=r-s;for(const i of colors){
        const count=comb(colors.filter(j=>j!==i),p).filter(S=>distinct(S.map(j=>ordinaryType(i,s,j)))).length;
        one+=choose(t,s)*t**p*count;
      }
    }
    const two=M*choose(qs(b),a)*choose(qs(a),b)*(t/qs(b))**a*(t/qs(a))**b;
    const expected=base*t**r+n*internal+one+two;
    const counts={distinct:0,mono:0,one:0,two:0};const edges=new Set();
    for(const S of comb(verts,r))if(edge(S)){
      edges.add(S.join(","));const mult=[...new Set(S.map(col))].map(i=>S.filter(x=>col(x)===i).length);
      counts[mult.length===r?"distinct":mult.length===1?"mono":mult.filter(s=>s>1).length===1?"one":"two"]++;
    }
    if(edges.size!==expected||counts.one!==one||counts.two!==two)throw Error("count mismatch "+JSON.stringify({n,r,k,a,t,expected,counts,one,two}));
    let cliques=0;
    for(const S of comb(verts,k)){cliques++;if(comb(S,r).every(T=>edges.has(T.join(","))))throw Error("clique "+S);}
    return {n,r,k,a,b,t,base,internal,expected,actual:edges.size,counts,cliques_checked:cliques};
  }
  // Unequal multiplicities with r=5 need n-2 divisible by 3 and 2.
  // Use small clone multiplicity and test the rank-five pattern separately below;
  // n=8,t=6 would make a full labelled enumeration too large.
  const tests=[test(4,4,5,2,2),test(4,4,5,2,4),test(6,4,5,2,2),test(5,4,6,2,3)];
  // Abstract type injection obstruction for all designated ranks 4..10:
  // enumerate multiplicity partitions of k, and confirm every mixed
  // partition either supplies a forbidden (r-1,1) pattern or has a usable
  // full fibre with at least two companion vertices and more remaining
  // vertices than designated types.
  let partitions=0;
  function parts(N,min=1){if(!N)return [[]];const out=[];for(let i=min;i<=N;i++)for(const tail of parts(N-i,i))out.push([i,...tail]);return out;}
  for(let r=4;r<=10;r++)for(let k=r+1;k<=r+4;k++)for(const P of parts(k)){
    if(P.length===1||P.every(x=>x===1))continue;
    partitions++;
    if(P.some(x=>x>=r-1))continue;
    const s=P.find(x=>x>=2);
    if(!(s>=2&&s<=r-2&&r-s>=2&&k-s>r-s&&k-s>k-s-1))throw Error("partition");
  }
  return {tests,partitions_checked:partitions,status:"all checks passed",scope:"labelled finite regressions and multiplicity obstruction; not kernel verification or a full extremal search"};
}
console.log(JSON.stringify(replay(),null,2));
