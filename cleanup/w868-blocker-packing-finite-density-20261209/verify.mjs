function verify(){
 let graphs=0,cases=0,weak=0,contractions=0,subsetChecks=0,thresholdCases=0,adjacentChecks=0,improvementCases=0;
 function check(b){if(!b)throw Error("assertion failed")}
 function parts(n){let out=[];function rec(a,m){if(a.length===n){if(m>=1)out.push(a);return}for(let i=0;i<=m+1;i++)rec([...a,i],Math.max(i,m))}rec([0],0);return out}
 function connected(g){let seen=new Set([0]);for(let t=0;t<g.length;t++)for(let i of [...seen])for(let j=0;j<g.length;j++)if(g[i][j])seen.add(j);return seen.size===g.length}
 function quotient(g,p){let t=Math.max(...p)+1,h=Array.from({length:t},()=>Array(t).fill(0));for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++)if(p[i]!==p[j]){h[p[i]][p[j]]+=g[i][j];h[p[j]][p[i]]+=g[i][j]}return h}
 function ec(g,mask){let z=0;for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++)if((mask>>i&1)&&(mask>>j&1))z+=g[i][j];return z}
 for(let n=2;n<=4;n++){let es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);let ps=parts(n);for(let code=0;code<4**es.length;code++){let g=Array.from({length:n},()=>Array(n).fill(0));let c=code;for(let [i,j] of es){g[i][j]=g[j][i]=c%4;c=Math.floor(c/4)}if(!connected(g))continue;graphs++;
 for(let k=1;k<=2;k++)for(let s=0;s<=2;s++){cases++;for(let p of ps){let h=quotient(g,p),t=h.length;if(ec(h,(1<<t)-1)>k*(t-1)+s)continue;weak++;while(true){t=h.length;let bad=0;for(let mask=1;mask<(1<<t);mask++){let a=mask.toString(2).replace(/0/g,"").length;subsetChecks++;if(ec(h,mask)>k*(a-1)+s){bad=mask;break}}if(!bad)break;check(bad!==(1<<t)-1);let q=[],next=1;for(let i=0;i<t;i++)q.push(bad>>i&1?0:next++);h=quotient(h,q);contractions++;check(h.length>=2&&connected(h)&&ec(h,(1<<h.length)-1)<k*(h.length-1))}check(connected(h)&&h.length>=2)}}}}
 function fall(n,b){let z=1n;for(let j=0;j<b;j++)z*=BigInt(n-j);return z}
 for(let n=2;n<=120;n++)for(let r=0;r<=Math.min(20,n);r++){let b=Math.min(r,n-2),l=Math.max(2,Math.ceil((n-b)/(b+1))),f=BigInt(l)*fall(n-l,b);check(l<=n-b);thresholdCases++;for(let a=2;a<=n-b;a++){check(BigInt(a)*fall(n-a,b)<=f);adjacentChecks++}let N=BigInt(n*(n-1))*fall(n-2,b);let oldN=BigInt(n)*(r===0?1n:BigInt(r+1)**BigInt(r+1)),oldD=r===0?1n:BigInt(r)**BigInt(r);if(N*oldD<oldN*f)improvementCases++;}
 return {graphs,cases,weak,contractions,subsetChecks,thresholdCases,adjacentChecks,improvementCases}
}
console.log(JSON.stringify(verify(),null,2));
