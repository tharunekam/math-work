/* W102 order-three rank-one quotient: exact independent physical-orbit replay. */
function replay(){
 const range=n=>Array.from({length:n},(_,i)=>i), F=range(27), a=9, mod=x=>(x%3+3)%3;
 const dec=x=>[Math.floor(x/9),Math.floor(x/3)%3,x%3], enc=v=>v.reduce((s,x)=>3*s+mod(x),0);
 const add=(x,y)=>enc(dec(x).map((v,i)=>v+dec(y)[i])), neg=x=>enc(dec(x).map(v=>-v)), dir=x=>Math.min(x,neg(x));
 const A=F.map(x=>F.map(y=>add(x,y))), N=F.map(neg), P=F.filter(x=>x&&dir(x)===x);
 const mask=xs=>xs.reduce((m,x)=>m|(1<<x),0), points=m=>F.filter(x=>m>>x&1), all=(1<<27)-1;
 const pop=m=>{let k=0;while(m){m&=m-1;k++}return k};
 const shift=(m,x)=>mask(points(m).map(y=>A[x][y]));
 const canonical=m=>Math.min(...points(m).map(x=>shift(m,N[x])));
 function* comb(xs,k,i=0,s=[]){if(!k){yield s;return}for(let j=i;j<=xs.length-k;j++)yield*comb(xs,k-1,j+1,[...s,xs[j]])}
 const Q=[...comb(P,4)].filter(q=>[...comb(q,2)].every(([x,y])=>!q.includes(dir(A[x][y]))&&!q.includes(dir(A[x][N[y]]))));
 if(Q.length!==234)throw Error("quadrangles");
 // Physical orbit (h,u1,v,t), normalized by t=1. h starts at label c.
 function point(c,v,j){const h=A[c][enc([j===2?1:0,j*dec(v)[1],j*dec(v)[2]])];return [...dec(h),j,...dec(v).slice(1),1]}
 const equal=(x,y)=>x.every((v,i)=>v===y[i]), zeroSum=(x,y,z)=>x.every((v,i)=>mod(v+y[i]+z[i])===0);
 const O=F.map(c=>range(3).map(j=>point(c,0,j)));
 const localBad=new Set();
 // Directly reconstruct the third label from the negative sum of two physical points.
 const physical=new Map(O.flatMap((orb,c)=>orb.map(p=>[p.join(""),c])));
 for(const [x,y] of comb(O.flat(),2)){
  const z=x.map((v,i)=>mod(-v-y[i]));if(equal(z,x)||equal(z,y))continue;
  const k=physical.get(z.join(""));if(k!==undefined)localBad.add(mask([physical.get(x.join("")),physical.get(y.join("")),k]));
 }
 if([...localBad].some(m=>pop(m)===1))throw Error("single orbit");
 const dirs=[1,3,4,5], forbidden=dirs.map(v=>{
  const s=new Set();
  for(const j of range(3))for(const k of range(3)){
   const l=mod(-j-k),x=point(0,0,j),y=point(0,v,k),z=point(0,N[v],l);
   const c=enc(x.slice(0,3).map((w,i)=>-w-y[i]-z[i]));
   if(!zeroSum(x,y,point(c,N[v],l)))throw Error("physical sum");
   s.add(c);
  }return [...s];
 });
 let hist={},lineHist={},shapeHist={};
 const inc=(o,k)=>o[k]=(o[k]||0)+1;
 for(const q of Q){
  const by=range(8).map(()=>new Set());
  function search(S,R){
   by[S.length].add(canonical(mask(S)));
   if(S.length>=6)throw Error("six labels");
   for(let i=0;i<R.length;i++){
    const x=R[i],n=R.slice(i+1).filter(y=>!q.includes(dir(A[x][N[y]]))&&!localBad.has(mask([x,y]))&&S.every(z=>!localBad.has(mask([x,y,z]))));
    search([...S,x],n);
   }
  }
  search([0],F.slice(1).filter(x=>!q.includes(dir(x))&&!localBad.has(mask([0,x]))));
  const count=by.map(s=>s.size),max=count.findLastIndex(n=>n>0);
  inc(hist,JSON.stringify([q.includes(a),count.slice(2,6)]));
  const translated=by.map(s=>[...new Set([...s].flatMap(m=>F.map(x=>shift(m,x))))]);
  const cs=[...by[4]].sort((x,y)=>x-y),ct=cs.map(m=>F.map(x=>shift(m,x)));
  const tables=[];
  for(const ff of forbidden){
   const sumMask=(m,n)=>mask(points(m).flatMap(x=>points(n).map(y=>A[x][y])));
   const allowed=(m,n)=>all^mask(points(sumMask(m,n)).flatMap(s=>ff.map(f=>A[f][N[s]])));
   let witness=false;
   for(let i=2;i<=max;i++)for(let j=i;j<=max;j++)for(let k=j;k<=max;k++){
    if(i+j+k<12)continue;
    for(const m of by[i])for(const n of by[j]){
     const avail=allowed(m,n);
     if(translated[k].some(z=>(z&avail)===z)){
      if(i+j+k>12)throw Error("line exceeds twelve");
      witness=true;
     }
    }
   }
   if(!witness)throw Error("no twelve witness");
   inc(lineHist,"12");
   const triples=[];
   for(let i=0;i<cs.length;i++)for(let j=i;j<cs.length;j++){
    const avail=allowed(cs[i],cs[j]);
    for(let k=j;k<cs.length;k++)if(ct[k].some(z=>(z&avail)===z))triples.push([i,j,k]);
   }
   tables.push(triples);
  }
  let dom=new Set(range(cs.length));
  while(true){
   const next=new Set([...dom].filter(i=>tables.every(ts=>ts.some(t=>t.includes(i)&&t.every(j=>dom.has(j))))));
   if(next.size===dom.size)break;dom=next;
  }
  inc(shapeHist,JSON.stringify([q.includes(a),cs.length,tables.map(x=>x.length).sort((a,b)=>a-b),dom.size]));
 }
 const result={Q:Q.length,localBad:localBad.size,forbidden,hist,lineHist,shapeHist};
 if(lineHist["12"]!==936||Object.values(hist).reduce((a,b)=>a+b,0)!==234||shapeHist["[false,16,[122,122,123,129],14]"]!==108||shapeHist["[true,35,[286,286,286,299],31]"]!==72||shapeHist["[false,12,[60,60,60,60],8]"]!==54)throw Error(JSON.stringify(result));
 return result;
}
console.log(JSON.stringify(replay()));
