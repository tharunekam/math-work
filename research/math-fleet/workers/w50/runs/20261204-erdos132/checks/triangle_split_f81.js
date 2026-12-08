// Exact independent field arithmetic; F3[t]/(t^4+t-1).
// Run node triangle_split_f81.js.
const mod=x=>((x%3)+3)%3,dec=x=>Array.from({length:4},(_,i)=>Math.floor(x/3**i)%3),enc=v=>v.reduce((a,x,i)=>a+mod(x)*3**i,0),add=(a,b)=>enc(dec(a).map((x,i)=>x+dec(b)[i])),sub=(a,b)=>enc(dec(a).map((x,i)=>x-dec(b)[i]));
function shift(a){const [a0,a1,a2,a3]=dec(a);return enc([a3,a0-a3,a1,a2]);}
function mul(a,b){let r=0;for(const c of dec(b)){for(let i=0;i<c;i++)r=add(r,a);a=shift(a);}return r;}
const mt=Array.from({length:81},(_,a)=>Array.from({length:81},(_,b)=>mul(a,b)));
const st=Array.from({length:81},(_,a)=>Array.from({length:81},(_,b)=>sub(a,b)));
const squares=new Set(mt.map((r,i)=>r[i]));
const nonsq=Array.from({length:80},(_,i)=>i+1).find(x=>!squares.has(x));
for(let a=1;a<81;a++)if(!mt[a].includes(1))throw Error("not field");
for(const form of ["split","anisotropic"]){
 const norms=Array.from({length:6561},(_,i)=>{let x=Math.floor(i/81),y=i%81;return form==="split"?mt[x][y]:add(mt[x][x],mt[nonsq][mt[y][y]]);});
 let g=Array.from({length:81},()=>[]);norms.forEach((r,i)=>g[r].push(i));
 let checks=0, completions=0;
 for(let r=1;r<81;r++)for(let v of g[r]){
  let count=0;let vx=Math.floor(v/81),vy=v%81;
  for(let w of g[r]){
   checks++;let wx=Math.floor(w/81),wy=w%81;
   if(norms[81*st[wx][vx]+st[wy][vy]]===r){
    if(wx!==st[0][vx]||wy!==st[0][vy])throw Error("bad completion");count++;
   }
  }
  if(count!==1)throw Error("missing completion");completions+=count;
 }
 console.log(JSON.stringify({form,nonsq,checks,completions}));
}
const examples=[[0,82,564,1318,3162,4361,4525,4635,5197,5279,6032,6232,6314,6406,6488],[0,82,762,1318,1597,2682,2846,3162,3444,4361,4635,4717,4799,6032,6232,6314,6406]];
const palette=[1,2,42,43,75,76,77], expected=[[0,1,0,2,2,0,0],[2,0,2,2,1,0,2]];
for(let a of examples){
 let d=(i,j)=>mt[st[Math.floor(a[i]/81)][Math.floor(a[j]/81)]][st[a[i]%81][a[j]%81]];
 let t=Array(7).fill(0),m=Array(7).fill(0),edges=new Set(),total=0;
 for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){
  let r=d(i,j),k0=palette.indexOf(r);if(k0<0)throw Error("missing norm");m[k0]++;
  for(let k=0;k<j;k++)if(d(i,k)===r&&d(j,k)===r){
   t[k0]++;total++;
   for(let e of [[i,j],[i,k],[j,k]]){if(edges.has(e.join()))throw Error("overlap");edges.add(e.join());}
  }
 }
 if(t.some((v,i)=>v!==expected[a.length===15?0:1][i]))throw Error("wrong triangle counts");
 console.log(JSON.stringify({n:a.length,m,t,total,forcedLabels:7+t.filter(x=>x>0).length}));
}
