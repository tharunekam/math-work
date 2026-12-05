function integralModularLength(M) {
 const I=[1n,0n,0n,1n],S=[0n,-1n,1n,0n];
 const mm=([a,b,c,d],[x,y,z,w])=>[a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w],neg=x=>x.map(v=>-v);
 const [a0,b0,c0,d0]=M;if(a0*d0-b0*c0!==1n)throw Error("determinant");
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let sg of [1,-1]){
  let p=[...M];if(a)p=mm(S,p);if(b)p=mm(p,S);if(sg<0)p=neg(p);if(p.some(v=>v<0n))continue;
  let digits=[];while(p.join(",")!==I.join(",")){let [x,y,z,w]=p;
   if(y>=x&&w>=z){const ks=[];if(x>0n)ks.push(y/x);if(z>0n)ks.push(w/z);const k=ks.reduce((m,n)=>m<n?m:n);if(k<=0n)throw Error("L digit");digits.push([true,k]);p=[x,y-k*x,z,w-k*z];}
   else if(x>=y&&z>=w){const ks=[];if(y>0n)ks.push(x/y);if(w>0n)ks.push(z/w);const k=ks.reduce((m,n)=>m<n?m:n);if(k<=0n)throw Error("R digit");digits.push([false,k]);p=[x-k*y,y,z-k*w,w];}
   else throw Error("noncomparable columns outside identity");
  }
  digits.reverse();let q;
  if(!digits.length)q=BigInt((a+b)%2);
  else {let prev=!a;q=BigInt(a);for(const [sign,k] of digits){q+=k;if(prev&&!sign)q+=2n;prev=sign;}q+=BigInt(b)*(prev?1n:-1n);}
  let g=q;if(c0===0n&&a0===d0&&(a0===1n||a0===-1n)){const k=a0*b0;g=(k<0n?-k:k)+(a0===-1n?2n:0n);}
  return {projective:q,signed:g,prefix_s:a,suffix_s:b,runs:digits};
 }throw Error("missing positive chart");
}

function extremalSecond(integralModularLength){
 const I=[1n,0n,0n,1n],S=[0n,-1n,1n,0n],T=[1n,1n,0n,1n],Ti=[1n,-1n,0n,1n],P=[1n,0n,1n,1n],B=[10n,3n,3n,1n];
 const mul=([a,b,c,d],[x,y,z,w])=>[a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w],inv=([a,b,c,d])=>[d,-b,-c,a];
 const can=x=>x.find(v=>v!==0n)>0n?x:x.map(v=>-v),key=x=>can(x).join(","),sub=(x,y)=>x.map((v,i)=>v-y[i]),scale=x=>x.map(v=>11n*v);
 const off=[...new Set([I,S,T,mul(T,S),P,mul(S,Ti)].flatMap(x=>[I,S,T,Ti].map(y=>key(mul(x,y)))))].sort().map(x=>x.split(",").map(BigInt));
 const period=[1,1,1,0,0,0],cache=new Map();function len(x){const k=key(x);if(!cache.has(k))cache.set(k,Number(integralModularLength(x).projective));return cache.get(k);}
 function layers(j){const R=8*j,pairs=new Map(),based=new Set();for(let shift=0;shift<6;shift++)for(const a of [0,1])for(const b of [0,1]){
  const base=Array.from({length:12*j},(_,i)=>period[(shift+i)%6]),seq=a===b?base:[1-base[0],...base.slice(1),1-base[0]],pref=[a?S:I];for(const t of seq)pref.push(mul(pref.at(-1),t?T:P));
  const H=b?mul(pref.at(-1),S):pref.at(-1);if(len(H)>2*R+2)continue;based.add(key(H));const Hinv=inv(H);
  for(let t=0;t<seq.length;t++){const i=t-6*j;for(let h=0;h<off.length;h++){const g=mul(pref[t],off[h]);if(len(g)>R+1)continue;const y=mul(Hinv,g);if(len(y)>R+1)continue;if(Math.abs(i)>12)throw Error("outside");pairs.set([shift,a,b,i,h].join(","),[g,y]);}}
 }return [pairs,based];}
 function summary(edges){const adj=new Map();for(const [a,b] of edges){if(a===b)throw Error("self");for(const [u,v]of[[a,b],[b,a]]){if(!adj.has(u))adj.set(u,new Set());adj.get(u).add(v);}}let sizes=[],left=new Set(adj.keys());while(left.size){const u=left.values().next().value;left.delete(u);let stack=[u],n=0;while(stack.length){const y=stack.pop();n++;for(const z of adj.get(y))if(left.delete(z))stack.push(z);}sizes.push(n);}return{vertices:adj.size,pairs:[...adj.values()].reduce((a,b)=>a+b.size,0)/2,components:sizes.length,component_sizes:sizes.sort((a,b)=>a-b),ball_loss:adj.size-sizes.length};}
 const rows=[],data=[];for(const j of [2,3,4,5,6,7]){const [p,h]=layers(j);data[j]=p;for(const e of p.values())if(e.some(x=>x[2]===0n))throw Error("translation");rows.push({j,based:h.size,graph:summary([...p.values()].map(e=>e.map(key)))});}
 const e4=data[4],es=[];let mq=0;for(const [k,e]of e4){let ends=[];for(const t of[0,1]){let x=e[t],y=data[5].get(k)[t];if(sub(scale(y),x).join()!==data[6].get(k)[t].join()||sub(scale(data[6].get(k)[t]),y).join()!==data[7].get(k)[t].join())throw Error("recurrence");for(let i=0;i<4;i++)[x,y]=[sub(scale(x),y),x];const tmp=can([...y,...x]);mq=Math.max(mq,...tmp.slice(4).map(z=>Math.abs(Number(z))));if(tmp[2]===0n&&tmp[6]===0n)throw Error("axis");ends.push(tmp.join());}es.push(ends);}if(![5,6,7].every(j=>data[j].size===e4.size)||2*mq>=1309)throw Error("bounds");const stable=summary(es);return{offsets:off.length,parameter_templates:e4.size,max_Q:mq,stable_graph:stable,finite_checks:rows,projective_second_loss:stable.ball_loss-4,signed_second_loss:2*(stable.ball_loss-4)};}

console.log(JSON.stringify(extremalSecond(integralModularLength),null,2));
