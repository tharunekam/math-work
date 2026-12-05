export function buildPencilLedger(g,state,fixed){
 const {N,F,add,sub,opp,rep}=g,V=N*F,J=new Uint32Array(state.K),labels=new Uint8Array(state.st),D=new Int16Array(g.D);
 const Hs=[];
 for(const H of fixed){for(const [d,t]of H.cells){if(D[d]>=0&&D[d]!==t)throw Error('incompatible assumed cell');D[d]=D[opp[d]]=t;}Hs.push([0,...H.space,...H.space.map(d=>opp[d])]);}
 function root(A,i){let v=i;while(A[v]!==v)v=A[v];while(A[i]!==i){let k=A[i];A[i]=v;i=k;}return v;}
 let merges=0,adds=0,pencils=0;
 function unify(x,y){let a=root(J,x),b=root(J,y);if(a===b)return;if(labels[a]&&labels[b]&&labels[a]!==labels[b])throw {obstruction:true,kind:'opposite pencil membership labels',x,y,a,b};if(b<a)[a,b]=[b,a];J[b]=a;labels[a]|=labels[b];merges++;}
 const X=Array.from({length:F},()=>[]),pairs=Array.from({length:N},()=>[]);
 for(let f=0;f<F;f++){if(f===2)continue;const xs=X[f],o=f*N;for(let i=0;i<N;i++)if(state.st[state.K[o+i]]===1){
   for(const y of xs){pairs[sub(i,y)].push(o+y);pairs[sub(y,i)].push(o+i);}xs.push(i);
 }}
 const used=new Set;
 try{
 for(let d=1;d<N;d++)if(d===rep[d]&&D[d]>=0){const t=D[d],a=t?Math.min(d,rep[add(d,t)],rep[sub(d,t)]):d,key=N*a+t;
  if(used.has(key))continue;used.add(key);pencils++;
  const L=[0,d,sub(t,d)],lm=new Uint8Array(N),uf=Uint16Array.from({length:N},(_,i)=>i);for(const p of L)lm[p]=1;
  const join=(x,y)=>{let a=root(uf,x),b=root(uf,y);if(a===b)return false;if(b<a)[a,b]=[b,a];uf[b]=a;return true;};
  for(let x=0;x<N;x++)if(!lm[x])for(const l of L){const total=D[sub(l,x)];if(total<0)continue;const z=sub(total,add(l,x));if(lm[z])throw Error('incompatible pencil line');join(x,z);}
  const shifted=new Set;for(let j=1;j<3;j++)for(let i=0;i<j;i++)for(const c of pairs[sub(L[j],L[i])])shifted.add((c/N|0)*N+sub(L[i],c%N));
  const owners=[];for(const c of shifted){const f=c/N|0,w=c%N,other=X[f].map(p=>add(p,w)).filter(p=>!lm[p]);if(!other.length)throw Error('empty registered external set');for(const v of other)join(v,other[0]);owners.push([f,w,other[0]]);}
  for(const H of Hs)if(H.includes(d)&&H.includes(L[2])){const Q=H.filter(x=>!lm[x]);for(const z of Q)join(z,Q[0]);}
  let blocks;for(;;){const bm=new Map;for(let x=0;x<N;x++)if(!lm[x]){const c=root(uf,x);if(!bm.has(c))bm.set(c,[]);bm.get(c).push(x);}
   blocks=[...bm.values()].filter(x=>x.length>1);const big=blocks.find(x=>x.length>24);if(big)throw {obstruction:true,kind:'pencil exceeds 24 external points',d,t,points:big};
   let changed=false;for(const Q of blocks)for(let j=1;j<Q.length;j++)for(let i=0;i<j;i++){const total=D[sub(Q[i],Q[j])];if(total<0)continue;const z=sub(total,add(Q[i],Q[j]));if(!lm[z]&&join(z,Q[i]))changed=true;}if(!changed)break;
  }
  for(const [f,w]of owners)for(const Q of blocks){const c=f*N+sub(Q[0],w);for(let j=1;j<Q.length;j++)unify(c,f*N+sub(Q[j],w));}
  const grouped=new Map;for(const h of owners){const k=root(uf,h[2]);if(!grouped.has(k))grouped.set(k,[]);grouped.get(k).push(h);}
  for(const grp of grouped.values())if(grp.length>1){const [f,w]=grp[0];for(let j=1;j<grp.length;j++){const [h,v]=grp[j];for(let z=0;z<N;z++)unify(f*N+sub(z,w),h*N+sub(z,v));}}
  for(let j=1;j<owners.length;j++)for(let i=0;i<j;i++){const[f,w,q]=owners[i],[h,v,p]=owners[j];if(root(uf,q)!==root(uf,p))unify(f*N+sub(p,w),h*N+sub(q,v));}
 }
 for(let i=0;i<V;i++)J[i]=root(J,i);
 const coset=new Int16Array(N).fill(-1),H=Hs.at(-1);for(let x=0;x<N;x++)if(coset[x]<0)for(const h of H)coset[add(x,h)]=x;
 let changed;function mark(f,x,v,op){const id=J[f*N+x],old=labels[id];if(old&&old!==v)throw {obstruction:true,kind:op,f,x,id,old,v};if(!old){labels[id]=v;adds++;changed=true;}}
 do{changed=false;for(let f=0;f<F;f++){if(f===2)continue;const o=f*N,inside=[],have=new Uint8Array(N);
  for(let p=0;p<N;p++)if(labels[J[o+p]]===1){inside.push(p);have[p]=1;}
  for(let i=1;i<inside.length;i++)for(let j=0;j<i;j++){const x=inside[j],y=inside[i],t=D[sub(x,y)];if(t<0)continue;const z=sub(t,add(x,y));if(!have[z]){mark(f,z,1,'signed third');have[z]=1;inside.push(z);}}
  if(inside.length>27)throw {obstruction:true,kind:'plane capacity',f,points:inside};
  const gs=new Map;for(const p of inside){const k=coset[p];if(!gs.has(k))gs.set(k,[]);gs.get(k).push(p);}
  for(const [k,A]of gs)if(A.length>=3){const t=D[sub(A[0],A[1])],z=sub(t,add(A[0],A[1]));if(A.length===3&&A[2]===z)continue;if(inside.length!==A.length)throw {obstruction:true,kind:'coset noncollinear intersection',f,k,intersection:A};for(const h of H){const q=add(k,h);mark(f,q,1,'coset equality');if(!have[q]){have[q]=1;inside.push(q);}}}
  if(inside.length===27)for(let p=0;p<N;p++)if(!have[p])mark(f,p,2,'full plane complement');
 }}while(changed);
 const physical=new Uint8Array(V);let positive=0,exterior=0;for(let i=0;i<V;i++)if((i/N|0)!==2){const v=labels[J[i]];physical[i]=v;if(v===1)positive++;else if(v===2)exterior++;}
 return {K:J,st:labels,physical,stats:{merges,added_classes:adds,pencils,positive,exterior}};
 }catch(e){if(!e.obstruction)throw e;return {conflict:e,stats:{merges,added_classes:adds,pencils}};}
}
