/* W102: exact uniform translation-class obstruction, all offsets. */
function verify(){
 const F=Array.from({length:27},(_,i)=>i), mod=x=>(x%3+3)%3, d=x=>[Math.floor(x/9),Math.floor(x/3)%3,x%3], e=v=>v.reduce((s,x)=>3*s+mod(x),0), a=9;
 const A=F.map(x=>F.map(y=>e(d(x).map((v,i)=>v+d(y)[i])))), N=F.map(x=>e(d(x).map(v=>-v))), dir=x=>Math.min(x,N[x]), S3=(x,y,z)=>A[A[x][y]][z];
 const P=F.filter(x=>x&&x===dir(x)), mask=s=>s.reduce((m,x)=>m|(1<<x),0), pts=m=>F.filter(x=>m>>x&1);
 function* comb(xs,k,i=0,s=[]){if(!k){yield s;return}for(let j=i;j<=xs.length-k;j++)yield*comb(xs,k-1,j+1,[...s,xs[j]])}
 const Q=[...comb(P,4)].filter(q=>[...comb(q,2)].every(([x,y])=>!q.includes(dir(A[x][y]))&&!q.includes(dir(A[x][N[y]]))));
 const mats=[];
 for(const b of F)for(const c of F){
  const M=F.map(x=>{const [r,s,t]=d(x);return S3(9*r,e(d(b).map(y=>s*y)),e(d(c).map(y=>t*y)))});
  if(new Set(M).size===27)mats.push(M);
 }
 if(mats.length!==432||Q.length!==234)throw Error("group");
 const remain=new Set(Q.map(q=>q.join(","))),reps=[];
 while(remain.size){
  const q=[...remain][0].split(",").map(Number), orb=new Set(mats.map(M=>q.map(x=>dir(M[x])).sort((x,y)=>x-y).join(",")));
  for(const k of orb)if(!remain.delete(k))throw Error("orbit overlap");
  reps.push([q,orb.size]);
 }
 const dirs=[1,3,4,5], ff=dirs.map(v=>[0,A[N[a]][v],A[N[a]][N[v]]]);
 const out=[];
 for(const [q,n] of reps){
  const C=new Set();
  for(const rest of comb(F.slice(1),3)){
   const s=[0,...rest];
   if([...comb(s,2)].some(([x,y])=>[a,...q].includes(dir(A[x][N[y]]))))continue;
   if([...comb(s,3)].some(([x,y,z])=>[0,N[a]].includes(S3(x,y,z))))continue;
   C.add(Math.min(...s.map(x=>mask(s.map(y=>A[y][N[x]])))));
  }
  let eligible=0,checks=0,solutions=0,quadratic=0;
  for(const m of C){
   const s=pts(m), sums=new Set(s.flatMap(x=>s.flatMap(y=>s.map(z=>S3(x,y,z)))));
   const good=ff.map(f=>F.filter(h=>f.every(x=>!sums.has(A[x][N[h]]))));
   if(good.some(g=>!g.length))continue;
   eligible++;
   const goodset=good.map(g=>new Set(g));
   for(const x of good[0])for(const y of good[1])for(const z of good[2])if(goodset[3].has(N[S3(x,y,z)]))quadratic++;
   const rowBy=Array.from({length:27},()=>[]),colBy=Array.from({length:27},()=>[]);
   for(const x of good[0])for(const y of good[0])for(const z of good[0])rowBy[S3(x,y,z)].push([x,y,z]);
   for(const x of good[1])for(const y of good[1])for(const z of good[1])colBy[S3(x,y,z)].push([x,y,z]);
   for(const t of F)for(const r of rowBy[t])for(const c of colBy[t]){
    // Independently iterate the remaining cell entry, and calculate all six line sums directly.
    for(const x of F){
     const f=[[0,0,r[0]],[0,x,A[r[1]][N[x]]],[c[0],A[c[1]][N[x]],S3(r[2],N[A[c[0]][c[1]]],x)]];
     if(!goodset[2].has(S3(f[0][0],f[1][1],f[2][2])))continue;
     checks++;
     let ok=true;
     for(let b=0;b<3;b++){
      if(!goodset[2].has(S3(f[0][b],f[1][(1+b)%3],f[2][(2+b)%3]))||!goodset[3].has(S3(f[0][b],f[1][(b+2)%3],f[2][(b+1)%3]))){ok=false;break}
     }
     if(ok)solutions++;
    }
   }
  }
  out.push({q,n,classes:C.size,eligible,quadratic,checks,solutions});
 }
 const expected=[[72,35,30,9565959],[54,12,8,3188650],[108,16,14,6377296]];
 if(out.length!==3||out.some((r,i)=>[r.n,r.classes,r.eligible,r.checks].join(",")!==expected[i].join(",")||r.solutions||r.quadratic))throw Error(JSON.stringify(out));
 return out;
}
console.log(JSON.stringify(verify()));
