function audit(){
 const V=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3));
 const mod=x=>(x%3+3)%3;
 const enc=v=>v.reduce((a,x,i)=>a+x*3**i,0);
 const Q=V.map(([a,b,c,d])=>mod(2*a*b+a*c+a*d+b*c+b*d+c*d));
 const dif=(x,y)=>enc(V[x].map((a,j)=>mod(a-V[y][j])));
 const third=(x,y)=>enc(V[x].map((a,j)=>mod(-a-V[y][j])));
 const reps=V.map((_,i)=>i).filter(i=>i&&V[i].find(x=>x)===1);
 const O=reps.filter(i=>Q[i]===0);
 const dot=(x,y)=>mod(V[x].reduce((a,b,j)=>a+b*V[y][j],0));
 const tang=O.map(s=>reps.find(n=>dot(n,s)===0&&O.filter(t=>dot(n,t)===0).length===1));
 if(O.length!==10||tang.some(x=>x===undefined))throw Error("bad ovoid");
 const bins=V.map((_,i)=>tang.map((n,j)=>3*j+dot(n,i)));
 const sup=[0],table={};
 function record(M,pattern,w){
  const c=Array(30).fill(0);
  for(let i=0;i<sup.length;i++)for(const t of bins[sup[i]])c[t]+=w(i);
  let T=0;for(let i=0;i<30;i+=3)T+=Math.min(...c.slice(i,i+3));
  const key=M+":"+pattern;table[key]??={n:0,max:-1};table[key].n++;table[key].max=Math.max(table[key].max,T);
 }
 function score(){
  const k=sup.length;
  if(k>=2&&k+2<=8)for(let j=1;j<k;j++)for(const [a,b] of [[2,2],[1,3]])record(k+2,a+","+b,i=>i===0?a:i===j?b:1);
  if(k>=3&&k+3<=8)for(let i=1;i<k;i++)for(let j=i+1;j<k;j++)record(k+3,"2,2,2",l=>l===0||l===i||l===j?2:1);
 }
 function rec(cand){score();if(sup.length===6)return;
  for(let i=0;i<cand.length;i++){const x=cand[i],f=new Set(sup.map(y=>third(x,y)));sup.push(x);rec(cand.slice(i+1).filter(y=>Q[dif(x,y)]&&!f.has(y)));sup.pop();}
 }
 rec(V.map((_,i)=>i).filter(i=>Q[i]));return table;
}
console.log(JSON.stringify(audit()));
