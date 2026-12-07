// For each set partition of the unordered edges, choose the first independent
// reduced binary comparison rows, then exhaust every signed determinant.
function det(a){
  const b=a.map(r=>r.slice());let s=1,prev=1;
  for(let k=0;k<b.length-1;k++){
    let j=k;while(j<b.length&&!b[j][k])++j;if(j===b.length)return 0;
    if(j!==k){[b[j],b[k]]=[b[k],b[j]];s=-s;}
    const q=b[k][k];for(let i=k+1;i<b.length;i++)for(let y=k+1;y<b.length;y++){
      const z=(q*b[i][y]-b[i][k]*b[k][y])/prev;
      if(!Number.isInteger(z))throw Error("inexact Bareiss division");b[i][y]=z;
    }prev=q;
  }return s*b.at(-1).at(-1);
}
function table(n){
  const h=n-1,e=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)e.push([i,j]);
  const incidence=e.map(([a,b])=>Array.from({length:h},(_,i)=>Number(a===i+1)-Number(b===i+1)));
  const bit=incidence.map(r=>r.reduce((b,t,i)=>b+(Math.abs(t)<<i),0));
  const labels=Array(e.length).fill(0),memo=new Map,counts={};
  let total=0,rigid=0,tests=0,max=0;
  function test(){
    ++total;const first=[],basis=[],rows=[];
    for(let i=0;i<labels.length;i++){
      let a=first[labels[i]];if(a===undefined){first[labels[i]]=i;continue;}
      let t=bit[i]^bit[a];for(const v of basis)t=Math.min(t,t^v);if(!t)continue;
      basis.push(t);rows.push([i,a]);if(rows.length===h)break;
    }
    if(rows.length<h)return;
    ++rigid;const key=String(rows);
    if(!memo.has(key)){
      const hist={};let high=0;
      for(let m=0;m<2**h;m++){
        const A=rows.map(([i,j],k)=>incidence[i].map((v,b)=>v+((m>>k)&1?1:-1)*incidence[j][b]));
        const d=Math.abs(det(A));if(d%2!==1||d>=2**h)throw Error("bad sign determinant");
        hist[d]=(hist[d]||0)+1;high=Math.max(high,d);
      }
      memo.set(key,[hist,high]);
    }
    const [hist,high]=memo.get(key);for(const [d,c] of Object.entries(hist))counts[d]=(counts[d]||0)+c;
    tests+=2**h;max=Math.max(max,high);
  }
  function rec(i,k){if(i===labels.length){test();return;}for(let z=0;z<=k;z++){
    labels[i]=z;rec(i+1,Math.max(k,z+1));}}
  rec(0,0);return {n,all:total,fullBinaryRank:rigid,signDeterminants:tests,
                     distinctRowTuples:memo.size,absoluteSignDeterminants:counts,maximum:max};
}
const out={scope:"All partitions of edges up to K5; signed choices on the deterministic first full-rank subsystem for each parity-rigid partition. No realizability presupposed.",tables:[3,4,5].map(table)};
console.log(JSON.stringify(out,null,2));