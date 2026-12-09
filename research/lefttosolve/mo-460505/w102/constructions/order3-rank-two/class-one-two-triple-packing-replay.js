// Independent physical-coordinate replay; all 27 lifts; full projective direction masks.
function replay(){
 const m=x=>(x%3+3)%3, vec=(x,d)=>{let a=[];for(let i=0;i<d;i++){a.push(x%3);x=Math.floor(x/3)}return a}, num=a=>a.reduce((s,x,i)=>s+x*3**i,0), V=Array.from({length:729},(_,i)=>vec(i,6))
 const sub=(a,b)=>a.map((x,i)=>m(x-b[i])), plus=(a,b)=>a.map((x,i)=>m(x+b[i])), scale=(a,k)=>a.map(x=>m(k*x))
 const subtab=Array.from({length:729},(_,i)=>Uint16Array.from(V,v=>num(sub(V[i],v))))
 const canon=Uint16Array.from(V,v=>Math.min(num(v),num(scale(v,2))))
 const g=x=>num(plus(V[x],[0,V[x][0],V[x][1],0,V[x][3],V[x][4]]))
 const g5=x=>g(x)%243, H=x=>num([V[x][0],V[x][1],V[x][3],V[x][4]]), top=x=>V[x][0]+3*V[x][3]
 const orbit=(x,f)=>[x,f(x),f(f(x))], O5=[]
 for(let x=0;x<243;x++)if(top(x)&&Math.min(...orbit(x,g5))===x)O5.push(orbit(x,g5))
 if(O5.length!==72)throw Error("orbit count")
 const O6=O5.map(o=>[0,1,2].map(z=>{let a=orbit(o[0]+243*z,g);if(a.some((x,i)=>x%243!==o[i]))throw Error("projection");return a}))
 const Q=[[1,4,16,27,108,432,28,112,448],[1,4,16,27,108,432,57,228,642],[1,4,16,27,108,432,60,240,636],[1,4,16,27,108,432,68,236,647],[1,4,16,27,108,432,88,343,589],[1,4,16,27,108,432,91,337,592],[1,4,16,27,108,432,149,317,485],[1,4,16,82,328,583,83,332,590]]
 function rank(K){let a=K.slice(1).map(x=>sub(V[x],V[K[0]])),r=0;for(let j=0;j<6;j++){let i=a.findIndex((v,k)=>k>=r&&v[j]);if(i<0)continue;[a[r],a[i]]=[a[i],a[r]];a[r]=scale(a[r],a[r][j]);for(let k=r+1;k<a.length;k++)a[k]=sub(a[k],scale(a[r],a[k][j]));r++}return r}
 function mask(K){let u=0n;for(let j=0;j<9;j++)for(let k=0;k<j;k++){let d=canon[subtab[K[j]][K[k]]],bit=1n<<BigInt(d);if(!d||(u&bit)||canon[g(d)]===d)return null;u|=bit}return u}
 let blockId=new Map(),seq=0;for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++)blockId.set((1<<i)|(1<<j)|(1<<k),1n<<BigInt(seq++))
 if(seq!==84)throw Error("block IDs")
 function packing(L,k){if(k===0)return true;if(L.length<k)return false;
 // Independent graph: when searching for a clique, intersect adjacency bitsets.
 let adj=L.map(([a,b],i)=>L.reduce((s,[c,d],j)=>j>i&&!(a&c)&&!(b&d)?s|(1n<<BigInt(j)):s,0n))
 let ids=new Map(L.map((_,i)=>[1n<<BigInt(i),i]));
 function search(S,need){if(!need)return true;while(S){let bit=S&-S;S^=bit;if(search(S&adj[ids.get(bit)],need-1))return true}return false}
 return search((1n<<BigInt(L.length))-1n,k)
 }
 const result=[];
 for(let i=0;i<8;i++)for(const [a,b] of [[1,0],[0,1],[1,1],[1,2]]){
  const A=Q[i].map(x=>{let X=V[x].slice(0,3),Y=V[x].slice(3);return num(sub(scale(X,b),scale(Y,a)).concat((a?X:Y).slice(0,2)))})
  if(new Set(A.map(H)).size!==9)throw Error("A injection")
  let all=new Map(),lim=new Map(),nAll=0,nLim=0;
  for(let u=0;u<72;u++)for(let v=u+1;v<72;v++)for(let w=v+1;w<72;w++){
   const I=[u,v,w],tops=I.map(j=>top(O5[j][0]));if(new Set(tops).size!==3)continue;
   const B=I.flatMap(j=>O5[j]);if(new Set(B.map(H)).size!==9)continue;
   let cnt=new Uint8Array(243),ba=new Uint16Array(243),bb=new Uint16Array(243),bad=false;
   for(let j=0;j<9&&!bad;j++)for(let k=0;k<9;k++){let d=subtab[A[j]][B[k]];cnt[d]++;if(cnt[d]>3){bad=true;break}ba[d]|=1<<j;bb[d]|=1<<k}
   if(bad)continue;
   let AB=0n,BB=0n;
   for(let d=0;d<243;d++){if(cnt[d]===2){bad=true;break}if(cnt[d]!==3)continue;
    let points=A.filter((_,j)=>ba[d]&(1<<j)), sum=points.map(x=>vec(H(x),4)).reduce(plus);if(num(sum)===0){bad=true;break}
    let x=blockId.get(ba[d]),y=blockId.get(bb[d]);if(x===undefined||y===undefined||AB&x||BB&y){bad=true;break}AB|=x;BB|=y
   }
   if(bad)continue;
   let opposite=tops.some(x=>tops.includes(num(scale(vec(x,2),2))));
   for(let z=0;z<3;z++)for(let e=0;e<3;e++)for(let f=0;f<3;f++){
    let K=O6[u][z].concat(O6[v][e],O6[w][f]),M=mask(K);if(M===null)continue;
    let rk=rank(K);if(rk<5)continue;
    nAll++;all.set(M+":"+AB,[M,AB]);if(rk===6&&opposite){nLim++;lim.set(M+":"+AB,[M,AB])}
   }
  }
  let L=[...all.values()],R=[...lim.values()],three=packing(L,3),four=packing(L,4),restricted=packing(R,3);
  if(four||restricted||((i!==1&&i!==2)&&three)||nAll%3||nLim%3)throw Error("unexpected packing")
  result.push([i,a,b,nAll/3,L.length,nLim/3,R.length,+three,+four,+restricted])
 }
 return result
}
const rows=replay();
if(typeof console!=="undefined")for(const row of rows)console.log(row.join(" "));
