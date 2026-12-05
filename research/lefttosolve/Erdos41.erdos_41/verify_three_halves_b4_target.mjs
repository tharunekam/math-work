// Verify a target separation directly, keeping the remaining sign budgets.
// gap d from the largest term contributes (2/3)^d after normalization.
function targetCheck(terms, cutoff, perSign) {
  const p3=[1n], p2=[1n];
  function powers(d) {
    while(p3.length<=d){p3.push(3n*p3.at(-1));p2.push(2n*p2.at(-1));}
  }
  powers(cutoff);
  // The exact target is 4*(2/3)^cutoff.
  const num=4n*p2[cutoff],den=p3[cutoff];
  let nodes=0,maxGap=0;
  const seen=new Set();
  function verify(v,d,positive,negative,lastSign) {
    ++nodes;
    maxGap=Math.max(maxGap,d);
    seen.add([v,d,positive,negative,lastSign].join('/'));
    const abs=v<0n?-v:v;
    const margin=abs*den-num*p3[d];
    if(margin<=0n)return false;
    const left=terms-positive-negative;
    if(left===0)return true;
    const opposite=perSign===null?left:(v>0n?perSign-negative:perSign-positive);
    let scaled=margin;
    for(let e=d;;++e,scaled*=3n) {
      powers(e);
      // All later opposite-sign increments together are within the margin.
      if(BigInt(opposite)*p2[e]*den<=scaled)break;
      for(const sign of [1,-1]) {
        if(perSign!==null&&((sign===1&&positive===perSign)||(sign===-1&&negative===perSign)))continue;
        if(perSign!==null&&e===d&&sign!==lastSign)continue;
        const next=v*p3[e-d]+BigInt(sign)*p2[e];
        if(next===0n)continue;
        if(!verify(next,e,positive+Number(sign===1),negative+Number(sign===-1),sign))return false;
      }
    }
    return true;
  }
  const pass=verify(1n,0,1,0,1);
  return {terms,cutoff,perSign,pass,nodes,distinctNodes:seen.size,maxGap};
}
const eight=targetCheck(8,48,4);
const three=targetCheck(3,14,null);
if(!eight.pass||!three.pass)throw Error('target separation failed');
const value=n=>3n**BigInt(n)/2n**BigInt(n);
const pairs=[];
for(let i=21;i<48;i++)for(let j=i;j<48;j++)pairs.push([i,j,value(i)+value(j)]);
const sums=[];
for(const [,j,x] of pairs)for(const [k,,y] of pairs)if(j<=k)sums.push(x+y);
sums.sort((a,b)=>a<b?-1:a>b?1:0);
if(sums.length!==27405||sums.some((v,i)=>i>0&&v<=sums[i-1]))throw Error('quadruple collision');
const total=indices=>indices.reduce((s,i)=>s+value(i),0n);
const left=[20,23,25,34],right=[26,26,31,33],sum=total(left);
if(sum!==total(right)||sum!==1010537n)throw Error('counterexample failed');
console.log(JSON.stringify({eight,three,finite:{first:21,last:47,distinctSums:sums.length,
  minimum:String(sums[0]),maximum:String(sums.at(-1))},preceding:{left,right,sum:String(sum)}},null,2));
