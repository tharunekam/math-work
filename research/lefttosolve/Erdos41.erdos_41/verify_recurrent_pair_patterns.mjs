function multisets(A,k){
  const out=[];
  function rec(start,rest,pick,sum){
    if(rest===0){out.push([sum,pick.slice()]);return;}
    for(let i=start;i<A.length;i++){pick.push(i);rec(i,rest-1,pick,sum+A[i]);pick.pop();}
  }
  rec(0,k,[],0);return out;
}
function equal(a,b){return a.length===b.length && a.every((x,i)=>x===b[i]);}
let b3Patterns=0,anchored=0,unique=0,unoccupied=0;
for(const A of [[0,1,4,13],[7,9,15,33],[0,1,4,13,40],[0,6,14,23,47,68,120,252]]){
  const triples=multisets(A,3);if(new Set(triples.map(x=>x[0])).size!==triples.length)throw Error("bad test row");
  const D=new Map();
  for(const x of A)for(const y of A)if(x<y)D.set(y-x,[x,y]);
  const P=new Set(multisets(A,2).map(x=>x[0]));
  for(let mask=1;mask<2**12;mask+=2){
    const S=[];for(let i=0;i<12;i++)if(mask&(1<<i))S.push(i);
    let anchor=null;
    for(const s of S)for(const t of S)if(t>s&&D.has(t-s)){
      const f=D.get(t-s)[0];anchor=s-f;
    }
    if(anchor===null)continue;
    const occurrences=[...P].filter(t=>S.every(s=>P.has(t+s))).sort((x,y)=>x-y);
    b3Patterns++;if(!occurrences.length){unoccupied++;continue;}
    if(occurrences.length===1){unique++;continue;}
    const exact=A.map(x=>x-anchor).sort((x,y)=>x-y);
    if(!equal(exact,occurrences)||!S.every(s=>A.includes(s-anchor)))throw Error("anchor classification");
    anchored++;
  }
}
let generalTests=0;
for(const [A,m] of [[[0,1,5,25,125],2],[[0,1,7,49],3]]){
  const full=multisets(A,2*m);
  if(new Set(full.map(t=>t[0])).size!==full.length)throw Error("bad high-order row");
  const P=new Map(multisets(A,m));
  const labels=[...P.keys()].sort((x,y)=>x-y);
  for(let i=0;i<labels.length;i++)for(let j=i+1;j<labels.length;j++)for(let k=j;k<labels.length;k++){
    const base=labels[i],shape=[0,labels[j]-base,labels[k]-base];
    const tuples=shape.map(s=>P.get(base+s));
    const common=A.map((_,i)=>Math.min(...tuples.map(row=>row.filter(x=>x===i).length)));
    const size=common.reduce((u,v)=>u+v,0);
    const shift=base-common.reduce((sum,c,i)=>sum+c*A[i],0);
    const actual=labels.filter(t=>shape.every(s=>P.has(t+s)));
    const predicted=multisets(A,size).map(t=>t[0]+shift).sort((a,b)=>a-b);
    if(!equal(actual,predicted))throw Error("multiset intersection classification");
    generalTests++;
  }
}
console.log(JSON.stringify({b3Patterns,anchored,unique,unoccupied,generalTests}));
