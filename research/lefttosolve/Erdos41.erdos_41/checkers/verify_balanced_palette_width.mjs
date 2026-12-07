function sumsTriple(row) {
  const sums=new Set();
  for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const s=row[i]+row[j]+row[k];if(sums.has(s))return false;sums.add(s);
  }
  return true;
}
function need(row) {
  const n=row.length,l=Math.floor(n/2), edges=[];
  if(n%2===0)for(let i=0;i<l;i++)edges.push([i,n-1-i,2]);
  else {
    for(let i=0;i<l-1;i++)edges.push([i,n-1-i,2]);
    for(const [i,j] of [[l-1,l],[l-1,l+1],[l,l+1]])edges.push([i,j,1]);
  }
  const used=edges.map(([i,j])=>row[i]+row[j]);
  return {L:Math.min(...used),U:Math.max(...used),edges};
}
function perfect(row,L,U) {
  const n=row.length,mt=Array(n).fill(-1);
  function dfs(i,seen) {
    for(let j=0;j<n;j++) {
      const s=row[i]+row[j];
      if(i===j||seen[j]||s<L||s>U)continue;
      seen[j]=true;
      if(mt[j]===-1||dfs(mt[j],seen)){mt[j]=i;return true;}
    }
    return false;
  }
  for(let i=0;i<n;i++)if(!dfs(i,Array(n).fill(false)))return false;
  return true;
}
function audit(row) {
  const {L:l,U:u,edges}=need(row),n=row.length;
  const degree=Array(n).fill(0);
  for(const [i,j,w] of edges){degree[i]+=w;degree[j]+=w;}
  if(degree.some(v=>v!==2))throw Error('canonical fractional factor');
  const S=[...new Set(row.flatMap((a,i)=>row.slice(i+1).map(b=>a+b)))].sort((a,b)=>a-b);
  let tested=0,min=Infinity,trueCount=0;
  for(let lo=0;lo<S.length;lo++)for(let hi=lo;hi<S.length;hi++){
    const L=S[lo],U=S[hi],got=perfect(row,L,U);
    if(got!==(L<=l&&u<=U))throw Error('feasibility interval mismatch: '+row+' '+L+','+U);
    if(got){min=Math.min(min,U-L);trueCount++;}
    else {
      let cut=false;
      for(let a=1;a<=Math.ceil(n/2);a++)for(const inv of [false,true]){
        const weights=row.map((_,index)=>{
          const j=inv?n-1-index:index;
          return j<a?2:j>=n-(a-1)?0:1;
        });
        if(weights.reduce((a,b)=>a+b,0)!==n+1)continue;
        let valid=true;
        for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
          if(row[i]+row[j]>=L&&row[i]+row[j]<=U&&weights[i]+weights[j]>2)valid=false;
        if(valid)cut=true;
      }
      if(!cut)throw Error('missing deficit cut');
    }
    tested++;
  }
  if(min!==u-l||min>row.at(-1)-row[0])throw Error('critical width');
  return {n,anchors:row,checkedWindows:tested,admittingWindows:trueCount,criticalSpan:min,requiredInterval:[l,u]};
}
function main() {
  const a=[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566];
  const cases=[];
  for(let n=2;n<=11;n++)for(let i=0;i+n<=a.length&&i<4;i++){
    const v=a.slice(i,i+n);if(!sumsTriple(v))throw Error('seed');cases.push(audit(v));
  }
  for(let n=2;n<=9;n++)cases.push(audit(Array.from({length:n},(_,i)=>i*i+i)));
  return cases;
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));