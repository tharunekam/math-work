function finiteTest(){
const n=17,k=4,mask=(1<<n)-1,red=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>((j-i+n)%n)).reduce((a,d,j)=>a|([1,2,4,8,9,13,15,16].includes(d)?1<<j:0),0)),blue=red.map((r,i)=>mask^(r|(1<<i)));
function pc(x){let c=0;while(x){x&=x-1;c++}return c}
function cliques(adj){let a=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if((adj[i]>>j)&1)for(let l=j+1;l<n;l++)if(((adj[i]&adj[j])>>l)&1)a.push((1<<i)|(1<<j)|(1<<l));return a}
const R=cliques(red),B=cliques(blue),rw=red.map((_,i)=>R.find(x=>x&(1<<i))^(1<<i)),bw=blue.map((_,i)=>B.find(x=>x&(1<<i))^(1<<i));
if(R.length!==68||B.length!==68||R.some(x=>red.some((r,i)=>!(x&(1<<i))&&(r&x)===x))||B.some(x=>blue.some((r,i)=>!(x&(1<<i))&&(r&x)===x)))throw Error("Paley clique census");
function cap(adj,cs,s){if(cs.some(x=>(x&s)===x))return 3;for(let i=0;i<n;i++)if(((s>>i)&1)&&(adj[i]&s))return 2;return s?1:0}
const W=(u,v)=>[[0,0,0,0],[0,1,2,3],[0,2,5,8],[0,3,8,17]][u][v];
let rows=Array.from({length:18},(_,h)=>({h,count:0,sumSlack:0,sumAnchored:0,maxSlack:0,maxHits:0,zeroSlack:0}));
for(let E=1;E<=mask;E++){let h=pc(E),G=mask^E,seen=new Set(),total=0,anchor=0,row=rows[h];for(let v=0;v<n;v++)if(E&(1<<v)){let p=red[v]&G,u=k-1-cap(red,R,p),w=k-1-cap(blue,B,blue[v]&G),a=pc(E&rw[v]),b=pc(E&bw[v]),t=a+b;
if(u>1+a||w>1+b)throw Error("witness inequality");if(!seen.has(p)){total+=W(u,w);seen.add(p)} anchor+=W(1+a,1+b);row.maxHits=Math.max(row.maxHits,t)}
if(total<h||anchor<total)throw Error("fiber accounting");row.count++;row.sumSlack+=total-h;row.sumAnchored+=anchor-h;row.maxSlack=Math.max(row.maxSlack,total-h);if(total===h)row.zeroSlack++}
const result=rows.slice(1).map(x=>({...x,meanSlack:x.sumSlack/x.count,meanWitnessSlack:x.sumAnchored/x.count,expectationUpper:2*x.h*((1+(x.h-1)/(n-1))**(2*(k-2))-1)}));
if(result.some(x=>x.meanWitnessSlack>x.expectationUpper+1e-9)||result.reduce((a,x)=>a+x.count,0)!==131071)throw Error("mean bound");
return result;
}
console.log(JSON.stringify(finiteTest(), null, 2));
