import assert from 'node:assert/strict';
// Independent arithmetic: multiply by t using t^3=t+1, not polynomial convolution.
const d=Array.from({length:27},(_,x)=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)]);
const enc=([a,b,c])=>((a%3+3)%3)+3*((b%3+3)%3)+9*((c%3+3)%3);
const add=Array.from({length:27},(_,x)=>Uint8Array.from(d,v=>enc(v.map((a,i)=>a+d[x][i]))));
const neg=Uint8Array.from(d,v=>enc(v.map(a=>-a)));
const scale=(a,x)=>a===0?0:a===1?x:neg[x];
const shift=x=>{const [a,b,c]=d[x];return enc([c,a+c,b])};
const mul=(x,y)=>add[add[scale(d[y][0],x)][scale(d[y][1],shift(x))]][scale(d[y][2],shift(shift(x)))];
for(let x=1;x<27;x++)assert.equal(new Set(Array.from({length:27},(_,y)=>mul(x,y))).size,27);
const Qpts=Array.from({length:26},(_,i)=>i+1).filter(x=>x<neg[x]);
const norm=x=>Math.min(x,neg[x]);
const quadrangles=[];
for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++)for(let e=c+1;e<13;e++){
 const Q=[Qpts[a],Qpts[b],Qpts[c],Qpts[e]],set=new Set(Q);let ok=true;
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(set.has(norm(add[Q[i]][Q[j]]))||set.has(norm(add[Q[i]][neg[Q[j]]])))ok=false;
 if(ok)quadrangles.push(Q);
}
assert.equal(quadrangles.length,234);
// Explicit 81 graph orbits of nine affine points, labeled by (coset,s).
const O=Array.from({length:81},(_,id)=>Array.from({length:9},(_,k)=>{
 const x=k+9*Math.floor(id/27), h=add[id%27][neg[mul(x,x)]]; // 1/2=-1 in F3
 return [h,x];
}));
const idAt=new Map();for(let i=0;i<81;i++)for(const [h,k] of O[i]){const code=h+27*k;assert(!idAt.has(code));idAt.set(code,i)}assert.equal(idAt.size,729);
// On a projective line between two affine points, the other affine point is minus their sum.
// The point at infinity is their difference; it belongs to H iff their k coordinates agree.
const hits=Array.from({length:81},()=>Array.from({length:81},()=>new Set()));
const atH=Array.from({length:81},()=>Array.from({length:81},()=>new Set()));
for(let i=0;i<81;i++)for(let j=i;j<81;j++){
 const A=hits[i][j],B=atH[i][j];
 for(const [h,k] of O[i])for(const [h2,k2] of O[j]){
  if(h===h2&&k===k2)continue;
  A.add(idAt.get(neg[add[h][h2]]+27*neg[add[k][k2]]));
  if(k===k2)B.add(norm(add[h][neg[h2]]));
 }
 if(i!==j){hits[j][i]=A;atH[j][i]=B;}
 else assert(!A.has(i));
}
let pairs=0,positive=0;const maxhist={},shapesHist={},availHist={};
for(const Q of quadrangles){
 const pair=(a,b)=>!hits[a][a].has(b)&&!hits[b][b].has(a)&&!hits[a][b].has(a)&&!hits[a][b].has(b)&&!Q.some(h=>atH[a][b].has(h));
 const triple=(a,b,c)=>!hits[a][b].has(c)&&!hits[a][c].has(b)&&!hits[b][c].has(a);
 // The coordinate translation h -> h + u*c preserves the local H quadrangle and translates all labels in a fibre.
 let m=0;const shapes=[];
 function dfs(chosen,start){m=Math.max(m,chosen.length);if(chosen.length===4)shapes.push(chosen);
  for(let x=start;x<27;x++)if(chosen.every(a=>pair(a,x))&&chosen.every((a,i)=>chosen.slice(i+1).every(b=>triple(a,b,x))))dfs([...chosen,x],x+1);
 }
 dfs([0],1);maxhist[m]=(maxhist[m]||0)+1;
 if(m<4)continue;assert.equal(m,4);shapesHist[shapes.length]=(shapesHist[shapes.length]||0)+1;
 // A linear change h -> h + u*c + (third coefficient of k)*d independently normalizes first two fibre labels.
 for(const S0 of shapes)for(const S1 of shapes){pairs++;
  let allowed=new Set(Array.from({length:27},(_,i)=>i+54));
  for(const a of S0)for(const b of S1)for(const x of hits[a][b+27])allowed.delete(x);
  availHist[allowed.size]=(availHist[allowed.size]||0)+1;
  if(allowed.size>=4)positive++;
 }
}
assert.deepEqual(maxhist,{3:84,4:150});assert.equal(pairs,140400);assert.deepEqual(availHist,{0:124672,1:15728});assert.equal(positive,0);
console.log(JSON.stringify({quadrangles:quadrangles.length,maxhist,shapesHist,pairs,availHist,positive},null,2));
