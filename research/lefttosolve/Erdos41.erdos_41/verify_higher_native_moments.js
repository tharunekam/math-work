function verifyMomentTransfer() {
  let comparisons=0,records=0;
  const choose=(A,s)=>{
    const out=[];
    function add(u,start,depth){if(depth===s){out.push(u.slice());return}
      for(let j=start;j<A.length;j++){u.push(j);add(u,j,depth+1);u.pop()}}
    add([],0,0);return out
  };
  for(const [h,s,N,m] of [[3,1,5,3],[4,1,4,4],[5,1,4,5],[6,2,3,3],[7,2,3,3],[9,3,3,3]]) {
    const A=Array.from({length:N},(_,j)=>(2*h+1)**j),rep=new Map();
    const T=choose(A,s);
    for(const p of T)for(const n of T) {
      const a=Array(N).fill(0);for(const i of p)a[i]++;for(const i of n)a[i]--;
      const d=a.reduce((u,x,j)=>u+x*A[j],0), key=a.join(",");
      if(rep.has(d)&&rep.get(d)!==key)throw Error("ambiguous native vector");
      rep.set(d,key);
    }
    const choices=[...rep].slice(0,13); let good1=0,good2=0;
    function recur(j,d,vec){
      if(j===m){records++; if(d===0)good1++;if(vec.every(x=>x===0))good2++;if((d===0)!==vec.every(x=>x===0))throw Error("alias");return}
      for(const [x,sig] of choices){const e=sig.split(",").map(Number);recur(j+1,d+x,vec.map((a,i)=>a+e[i]))}
    }
    recur(0,0,Array(N).fill(0));if(good1!==good2)throw Error("moment");comparisons++;
  }
  return {orders_and_native_arities:comparisons,moment_records:records};
}

console.log(JSON.stringify(verifyMomentTransfer(),null,2));
