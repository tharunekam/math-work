"use strict";
// The returned nonnegative integer directions are suggestions for the exact graph
// verifier. Its suffix bounds, independently regenerated for every retained direction,
// are the proof. Floating point only selects directions and does not remove paths.
function train(n,L,C,tests,gram,visit,context,options={}){
 if(!tests.length)return {directions:[],closedByPlane:[],words:[]};
 const K=C[1][1].length,N=n-1,pg=context(n,L,gram),layers=[];
 visit(n,L,(i,cur,next,edges)=>{
  const edges3=Int32Array.from(edges),b=new Int32Array(next.length);
  for(let j=0;j<next.length;j++){
   const key=next[j],spent=key%(L+1),mask=(key-spent)/(L+1),p=pg.primitive(i,mask);
   const v=i===N?0:gram.diagTwice[i]*p*p+L*gram.off[i]*p-pg.correct(i,key,p),upper=Math.ceil(5*v/(6*n*n));
   if(!Number.isSafeInteger(5*v)||Math.abs(upper)>=2**31||BigInt(upper)*BigInt(6*n*n)<BigInt(5*v))throw Error('invalid Gram edge price');
   b[j]=upper;
  }layers.push({i,cur:cur.length,next:next.length,b,e:edges3});
 });
 const memo=new Map();
 function maximize(d){
  const key=d.join(',');if(memo.has(key))return memo.get(key);
  const nz=d.map((x,j)=>[j,x]).filter(([,x])=>x),chg=d[2]+d[3]+d[4];
  let tails=Float64Array.of(0),width=0n;const decisions=[];
  for(let h=layers.length-1;h>=0;h--){
   const y=layers[h],a=C[y.i],score=a.map(v=>v?nz.reduce((t,[j,w])=>t+v[j]*w,0):0),maxPrice=score.reduce((m,z)=>Math.max(m,Math.abs(z)),0);
   width+=BigInt(maxPrice)+BigInt(y.b.reduce((m,z)=>Math.max(m,Math.abs(z)),0))*BigInt(Math.abs(chg));
   if(width>BigInt(Number.MAX_SAFE_INTEGER))throw Error('training dot-product width');
   const high=new Float64Array(y.cur).fill(-Infinity),choice=new Int32Array(y.cur).fill(-1);
   for(let e=0;e<y.e.length;e+=3){const id=y.e[e],to=y.e[e+1],label=y.e[e+2];if(tails[to]===-Infinity)continue;
    const v=tails[to]+score[label]+chg*y.b[to];if(v>high[id]){high[id]=v;choice[id]=e;}}
   decisions[h]=choice;tails=high;
  }
  const word=Array(n).fill(0),features=Array(K).fill(0);let at=0;
  for(let h=0;h<layers.length;h++){
   const y=layers[h],e=decisions[h][at];if(e<0)throw Error('no maximizing path');const to=y.e[e+1],label=y.e[e+2];word[y.i]=label;
   for(let j=0;j<K;j++)features[j]+=C[y.i][label][j]+(j>=2&&j<=4?y.b[to]:0);
   at=to;
  }
  const sum=nz.reduce((t,[j,w])=>t+BigInt(w)*BigInt(features[j]),0n);
  if(sum!==BigInt(tails[0]))throw Error('support witness mismatch');
  const result={maximum:tails[0],word,features};memo.set(key,result);return result;
 }
 const unit=j=>Array.from({length:K},(_,i)=>+(i===j)),scale=[],constant=[];
 // These reference scales simply balance the floating point training features.
 for(let j=0;j<K;j++){
  const u=unit(j),hi=maximize(u).maximum,neg=maximize(u.map(x=>-x)).maximum;scale[j]=Math.max(1,hi+neg);constant[j]=hi+neg===0;
 }
 const found=new Map(),closed=[],words=new Map(),rounds=options.rounds||45;
 for(let test=0;test<tests.length;test++){
  const t=tests[test],a=Array(K).fill(0),live=new Set(),top=[];let best=Infinity,stalled=0;
  for(let j=0;j<K;j++)if(maximize(unit(j)).maximum>=t[j])live.add(j);else{closed.push({test,axis:unit(j)});break;}
  if(live.size!==K)continue;
  for(let k=0;k<rounds;k++){
   const amax=Math.max(...a),w=a.map((v,j)=>constant[j]?0:Math.exp(Math.max(-35,v-amax))/scale[j]),u=Math.max(...w),raw=w.map(v=>Math.round((options.grid||256)*v/u));
   const d=raw.some(v=>v>0)?raw:unit(0),id=d.join(','),p=maximize(d),margin=d.reduce((x,v,j)=>x+BigInt(v)*BigInt(t[j]),0n)-BigInt(p.maximum);
   if(margin>0n){found.set(id,d);closed.push({test,axis:d,margin:String(margin)});break;}
   const gap=p.features.map((v,j)=>(v-t[j])/scale[j]),mn=Math.min(...gap);
   if(mn>=0)words.set(p.word.join(','),p.word);
   const measure=Number(-margin)/d.reduce((z,c,j)=>z+c*scale[j],0);if(!top.some(z=>z.id===id)){top.push({id,d,measure});top.sort((a,b)=>a.measure-b.measure);if(top.length>4)top.pop();}if(measure<best-1e-9){best=measure;stalled=0;}else stalled++;
   const rate=(options.rate||4)/Math.sqrt(1+k/10);for(let j=0;j<K;j++)a[j]-=rate*gap[j];
   if(stalled>=12){for(let j=0;j<K;j++)a[j]-=2*rate*gap[j];stalled=0;}
  }for(const z of top)found.set(z.id,z.d);
 }
 return {directions:[...found.values()],closedByPlane:closed,words:[...words.values()]};
}
module.exports={train};