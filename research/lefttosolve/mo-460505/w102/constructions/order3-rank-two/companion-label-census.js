// Exact enumeration of the necessary simultaneous companion label counts.
function labelCensus(){
 const mod=x=>(x%3+3)%3, v=x=>[x%3,Math.floor(x/3)], enc=(a,b)=>mod(a)+3*mod(b), minus=(x,y)=>enc(v(x)[0]-v(y)[0],v(x)[1]-v(y)[1]), neg=x=>minus(0,x), dir=x=>Math.min(x,neg(x));
 const S=[0,1,3,4], L=[1,2,3,4,5,6,7,8], triples=[];
 for(let a=1;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++)triples.push([a,b,c]);
 const opp=T=>T.some(x=>T.includes(neg(x)));
 function decom(count,n,op){let out=0;function rec(k,start){if(k===n){if(count.every(x=>x===0))out++;return}for(let i=start;i<triples.length;i++){let T=triples[i];if(op&&!opp(T)||T.some(x=>!count[x-1]))continue;T.forEach(x=>count[x-1]--);rec(k+1,i);T.forEach(x=>count[x-1]++)}}rec(0,0);return out}
 let rows=[];
 for(const cap of [[3,2,2,1],[3,2,1,2],[3,1,2,2],[2,2,2,2]]){
 const C=cap.map(()=>Array(8).fill(0)), totals=cap.map(()=>0), choices=L.map(l=>{let o=[];for(let a=0;a<=cap[0];a++)for(let b=0;b<=cap[1];b++)for(let c=0;c<=cap[2];c++)for(let d=0;d<=cap[3];d++){let r=[a,b,c,d];if(a+b+c+d!==3)continue;let I=r.map((x,i)=>x?i:-1).filter(i=>i>=0);if(I.length===1||I.length===2&&dir(minus(S[I[0]],S[I[1]]))===dir(l))o.push(r)}return o});
 let n=0,ncap=0,nop=0,ways=0;
 function dfs(k){if(k===8){if(totals.some((x,i)=>x!==3*cap[i]))return;n++;if(C.some(c=>L.some(l=>c[l-1]+c[neg(l)-1]>3)))return;ncap++;let d=C.map((c,i)=>decom(c.slice(),cap[i],cap.includes(3)&&cap[i]!==3));if(d.every(Boolean)){nop++;ways+=d.reduce((a,b)=>a*b,1)}return}
 for(const r of choices[k]){if(r.some((x,i)=>totals[i]+x>3*cap[i]||totals[i]+x+(7-k)*cap[i]<3*cap[i]))continue;r.forEach((x,i)=>{C[i][k]=x;totals[i]+=x});dfs(k+1);r.forEach((x,i)=>totals[i]-=x)}}
 dfs(0);rows.push({cap,counts:choices.map(x=>x.length),n,ncap,nop,ways})}
 return rows
}
console.log(JSON.stringify(labelCensus(),null,2));
