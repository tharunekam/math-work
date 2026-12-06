// Independent labeled local-packing replay. Uses sets, not bitmasks, and enumerates
// every (not only translation-normalized) selected subset of a nine-point cell.
const P=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);
const range=n=>Array.from({length:n},(_,i)=>i), mod=x=>(x%3+3)%3;
function* comb(xs,k,i=0,a=[]){if(!k){yield a;return;}for(let l=i;l<=xs.length-k;l++)yield* comb(xs,k-1,l+1,[...a,xs[l]]);}
function* cart(xs,a=[]){if(xs.length===a.length){yield a;return;}for(const x of xs[a.length])yield*cart(xs,[...a,x]);}
function dir(a,b){let [x,y]=P[a].map((v,i)=>mod(v-P[b][i]));if(!y)return 0;if(!x)return 1;return x===y?2:3;}
const shapes={J:[[],[],[],[]],D:[[],[],[],[]],E:[[],[],[],[]]};
for(const s of comb(range(9),3)){
 const ds=[dir(s[0],s[1]),dir(s[0],s[2]),dir(s[1],s[2])];
 if(ds.every(d=>d===ds[0]))shapes.J[ds[0]].push(s);
 if(new Set(ds).size===3)shapes.D[range(4).find(d=>!ds.includes(d))].push(s);
}
for(const a of range(9))for(const b of range(9))if(a!==b)shapes.E[dir(a,b)].push([a,a,b]);
shapes.R=shapes.D;
const cellCache=new Map(), chartCache=new Map();
function cell(large,j,size,w,rows){const key=JSON.stringify([large,j,size,w,rows]);if(cellCache.has(key))return cellCache.get(key);
 let result=new Map();const forbidden=large?[0,1]:[2,3,...range(j)];
 if(!size&&w)return [];
 for(const S of comb(range(9),size)){
  if(size===2&&forbidden.includes(dir(...S)))continue;
  const candidates=rows.map(([typ,c])=>shapes[typ][c].filter(A=>{
   const count=A.filter(p=>S.includes(p)).length;
   return typ==='J'?count<=1:typ==='E'?count===2&&S.includes(A[0]):true;
  }));
  function go(i,used,degs,counts){
   if(i===rows.length){if(degs.reduce((s,d)=>s+Math.max(0,Math.ceil((d-1)/3)),0)<=w)result.set(counts.join(','),counts);return;}
   for(const a of candidates[i]){
    const non=a.filter(p=>!S.includes(p));if(non.some(p=>used.has(p)))continue;
    go(i+1,new Set([...used,...non]),S.map((p,k)=>degs[k]+a.filter(x=>x===p).length),[...counts,a.length-non.length]);
   }
  }
  go(0,new Set(),S.map(()=>0),[]);
 }
 const r=[...result.values()];cellCache.set(key,r);return r;
}
function chart(large,j,w,rows){let key=JSON.stringify([large,j,w,rows]);if(chartCache.has(key))return chartCache.get(key);const out=new Map();
 for(const s of cart([range(3),range(3),range(3)])){
  if(s.reduce((a,b)=>a+b)!==(large?4:2))continue;
  const vals=rows.map((r,d)=>cell(large,j,s[d],w[d],r.map(z=>z.slice(1))));
  for(const cs of cart(vals)){
   const a=[0,0,0,0,0];cs.forEach((v,d)=>v.forEach((x,i)=>a[rows[d][i][0]]+=x));
   if(a[4]=== (large?3:0))out.set(a.slice(0,4).join(','),a.slice(0,4));
  }
 }
 const r=[...out.values()];chartCache.set(key,r);return r;
}
const profiles=[[[0,2,2],[0,2,2]],[[1,0,3],[2,1,1]],[[1,3,0],[2,1,1]],[[2,1,1],[1,0,3]],[[2,1,1],[1,3,0]]];
const V=P.map(([x,y])=>[x,y,mod(x+y),mod(x-y)]);
const t=[1,3,0,2], dirIndex=[0,2,1,3];
const parity=[...comb(range(4),2)].map(s=>range(4).map(i=>+s.includes(i)));
let all=[];
for(let k=0;k<5;k++)for(let j=1;j<=2;j++){
 const w=[[1,0,0],[1,0,0],...profiles[k]], K=V.filter(p=>p.reduce((a,d,t)=>a+w[t][d],0)===5);
 if(K.length!==4)throw Error('hyperplanes');let input=0,survive=0;
 for(const J of comb(range(4),2))for(const q of cart([range(j),range(j)]))for(const p of parity)for(const e of cart([range(4),range(4)])){
  input++;const D=range(4).filter(i=>!J.includes(i)), target=range(4).map(i=>J.includes(i)?3:4);let dp=[[0,0,0,0]];
  for(let i=0;i<4;i++){
   const rows=[[],[],[]];J.forEach((l,z)=>rows[K[l][i]].push([l,'J',q[z]]));
   D.forEach((l,z)=>rows[K[l][i]].push([l,e[z]===i?'E':'D',dirIndex[(2*p[z]-t[i]+4)%4]]));
   if(i>=2)rows.forEach(r=>r.push([4,'R',dirIndex[(2*p[i]-t[i]+4)%4]]));
   const vals=chart(i>=2,j,w[i],rows);const nxt=new Map();
   for(const a of dp)for(const b of vals){const x=a.map((v,l)=>v+b[l]);if(x.every((v,l)=>v<=target[l]))nxt.set(x.join(','),x);}
   dp=[...nxt.values()];if(!dp.length)break;
  }
  if(dp.some(x=>x.every((v,l)=>v===target[l])))survive++;
 }
 all.push([k,j,input,survive]);console.log(k,j,input,survive);
}
const expected=[[324,1296],[286,1208],[286,1208],[286,1208],[286,1208]];
if(all.some(([k,j,n,s])=>s!==expected[k][j-1]||n!==576*j*j))throw Error('counts mismatch');
