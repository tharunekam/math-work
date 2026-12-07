"use strict";
const {makePrimeOracle}=require("./checked-primes.cjs");
const evidence=require("./sharp-bounds.json");
const extremizers=require("./extremizers.json");
const oracle=makePrimeOracle();
const certs=new Map(), rows=[{parent:null,prime:43,remaining:46,exponent:24,c:2,X:[13,19,31,43]}];
const edges=new Map(), full=[];
function certify(p) {
  if(certs.has(p))return;
  if(p===2){certs.set(2,{n:2,witness:null,factors:[]});return;}
  if(!oracle.prime(p))throw Error("Composite in witness history");
  const factors=oracle.factors(p-1);
  factors.forEach(certify);
  const m=BigInt(p), order=m-1n, unique=[...new Set(factors)];
  let w=2n;
  while(w<m){
    if(oracle.pow(w,order,m)===1n && unique.every(q=>
      oracle.gcd((oracle.pow(w,order/BigInt(q),m)+m-1n)%m,m)===1n))break;
    w++;
  }
  if(w===m)throw Error("No Lucas witness");
  certs.set(p,{n:p,witness:Number(w),factors});
}
for(const result of evidence){
  const family=extremizers.find(r=>r.root===result.root.b);
  if(!family || family.strictlyNonterminal!==family.strictWords.length) throw Error("Missing strict family");
  for(const [example,tail] of family.strictWords.entries()){
    const path=[47,61,127,151,result.root.b,...tail];
    if(path.length!==46)throw Error("Incorrect registered depth");
    let parent=0;
    for(const [depth,p] of path.entries()){
      const state=rows[parent], removed=state.X.filter(q=>(p+1)%q===0);
      let v=p+1,k=0,j=0;
      while(v%2===0){v/=2;k++;}
      while(v%3===0){v/=3;j++;}
      if(k<1||j>state.c||p<=state.prime||state.remaining<=0||[23,137,547].includes(p)||
         removed.reduce((a,q)=>a*BigInt(q),1n)!==BigInt(v))throw Error("Illegal generator");
      const key=parent+"/"+p;
      if(!edges.has(key)){
        const X=[...state.X.filter(q=>!removed.includes(q)),p].sort((a,b)=>a-b);
        const row={prime:p,parent,k,j,ordinary:removed,remaining:state.remaining-1,
          exponent:state.exponent+k,c:state.c-j,X};
        const weight=6n*3n**BigInt(row.c)*X.reduce((a,q)=>a*BigInt(q),1n);
        if(2n**BigInt(row.exponent)>=weight)throw Error("Terminal prefix at "+p);
        edges.set(key,rows.length);rows.push(row);
      }
      parent=edges.get(key);
      if(depth===4){
        const s=rows[parent];
        if(s.remaining!==41 || s.c!==0 || s.exponent!==result.root.exponent ||
            JSON.stringify(s.X)!==JSON.stringify(result.root.X))throw Error("Different registered child");
      }
      certify(p);
    }
    full.push({branch:result.root.b,example,threshold:result.threshold,fullWord:path,leaf:parent});
  }
}
process.stdout.write(JSON.stringify({rows,full,certs:[...certs.values()].sort((a,b)=>a.n-b.n)},null,2)+"\n");
