// Independent exhaustive comparison of three-petal templates with signed convex blocks.
// Run: node verify.mjs
const results=[];
for(let n=1;n<=5;n++){
 let p=[0,0,0], x=Array.from({length:3},()=>Array(n).fill(-1)), leaves=0, valid=0;
 const cmp=(a,b)=>Math.sign(a-b);
 function leaf(){leaves++;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=cmp(x[0][i],x[1][j]);if(a!==cmp(x[0][i],x[2][j])||a!==cmp(x[1][i],x[2][j]))return;}
  valid++;
  let signs=x[0].map((v,i)=>cmp(x[1][i],v));
  let rank=0, y=Array.from({length:3},()=>Array(n).fill(-1));
  for(let i=0;i<n;){let s=signs[i];if(!s){for(let row=0;row<3;row++)y[row][i]=rank;rank++;i++;continue;}
   let a=s===1?0:2,b=1,j=i+1;
   while(j<n&&signs[j]===s&&x[b][i]>x[a][j])j++;
   for(let k=0;k<3;k++){let row=s===1?k:2-k;for(let t=i;t<j;t++)y[row][t]=rank++;}
   i=j;
  }
  for(let i=0;i<3;i++)for(let j=0;j<n;j++)if(x[i][j]!==y[i][j])throw Error("block mismatch "+JSON.stringify(x));
 }
 function dfs(rank){if(p.every(v=>v===n)){leaf();return;}
  for(let a=0;a<3;a++)if(p[a]<n){x[a][p[a]++]=rank;dfs(rank+1);p[a]--;}
  if(p[0]===p[1]&&p[1]===p[2]&&p[0]<n){for(let a=0;a<3;a++)x[a][p[a]++]=rank;dfs(rank+1);for(let a=0;a<3;a++)p[a]--;}
 }
 dfs(0);
 let f=[1];for(let i=1;i<=n;i++)f.push(f[i-1]+2*f.slice(0,i).reduce((a,b)=>a+b,0));
 if(valid!==f[n])throw Error("count mismatch");
 results.push({n,leaves,valid,distinctEdgeTemplates:valid-1});
}
console.log(JSON.stringify(results,null,2));
