
function model(n,word){
 const N=1<<n,F=N-1,pop=new Uint8Array(N);for(let i=1;i<N;i++)pop[i]=1+pop[i&(i-1)];
 const G=Array.from({length:n},(_,i)=>new Int32Array(n).map((_,j)=>F&~((1<<i)|(1<<j))));
 const T=[],degree=Array(n).fill(0);let idx=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(word[idx++]==='1'){
  const t=(1<<i)|(1<<j)|(1<<k);T.push(t);degree[i]++;degree[j]++;degree[k]++;G[i][j]&=~(1<<k);G[i][k]&=~(1<<j);G[j][i]&=~(1<<k);G[j][k]&=~(1<<i);G[k][i]&=~(1<<j);G[k][j]&=~(1<<i);
 }
 if(idx!==word.length)throw Error('word length');const options=G.map((g,i)=>{
  const o=[];function rec(mask,can){o.push(mask);for(let m=can;m;m&=m-1){const b=m&-m,v=31-Math.clz32(b);rec(mask|b,(m^b)&g[v]);}}
  rec(0,F^(1<<i));o.sort((x,y)=>pop[y]-pop[x]);return o;
 });
 const C=Array.from({length:n+1},(_,k)=>k*(k-1)/2);
 return {n,N,F,pop,G,T,degree,options,C};
}
function split(M,minimumH,maximumH,emit){
 const {n,N,F,pop,options,C,T}=M,lo=n*(n-1)*(n-2)/6-T.length-maximumH,hi=n*(n-1)*(n-2)/6-T.length-minimumH;
 const allow=options.map((_,i)=>F^(1<<i)),need=Array(n).fill(0),R=Array(n).fill(0),cache=options.map(()=>new Map);
 const lookup=(i,a,b)=>{const key=a+b*N;let m=cache[i].get(key);if(m!==undefined)return m;
   for(const v of options[i])if(!(v&~a)&&(v&b)===b){cache[i].set(key,v);return v;}cache[i].set(key,-1);return -1;};
 let nodes=0,count=0;function go(rem,sum){
   nodes++;if(sum>hi)return;if(!rem){if(sum>=lo){emit(R,n*(n-1)*(n-2)/6-T.length-sum);count++;}return;}
   let cap=sum;const best=new Int16Array(n);for(let z=rem;z;z&=z-1){let i=31-Math.clz32(z&-z);best[i]=lookup(i,allow[i],need[i]);if(best[i]<0)return;cap+=C[pop[best[i]]];}
   if(cap<lo)return;let score=-1,u=-1,v=-1,used=0,loss=0;
   for(let m=rem;m;m&=m-1){let i=31-Math.clz32(m&-m);for(let z=best[i]&rem&~((2<<i)-1);z;z&=z-1){
    const bit=z&-z,j=31-Math.clz32(bit);if(!(best[j]>>i&1))continue;
    const ii=lookup(i,allow[i]^bit,need[i]),jj=lookup(j,allow[j]^(1<<i),need[j]);const di=ii<0?100:C[pop[best[i]]]-C[pop[ii]],dj=jj<0?100:C[pop[best[j]]]-C[pop[jj]];
    const value=1000*Math.min(di,dj)+di+dj,p=bit|(1<<i);if(!(used&p)&&di&&dj){used|=p;loss+=Math.min(di,dj);if(cap-loss<lo)return;}
    if(value>score){score=value;u=i;v=j;}
   }}
   if(u>=0){
     const vBit=1<<v,uBit=1<<u;
     if(!(need[u]&vBit)){allow[u]^=vBit;go(rem,sum);allow[u]^=vBit;}
     if(!(need[v]&uBit)){const old=need[u];need[u]|=vBit;allow[v]^=uBit;go(rem,sum);allow[v]^=uBit;need[u]=old;}
     return;
   }
   let shortest=1e6,selected=-1,choices;
   for(let z=rem;z;z&=z-1){let i=31-Math.clz32(z&-z), lower=lo-cap+C[pop[best[i]]],ans=[];
    for(const x of options[i]){const f=C[pop[x]];if(f<lower)break;if(sum+f<=hi&&!(x&~allow[i])&&(x&need[i])===need[i]){ans.push(x);if(ans.length>=shortest)break;}}
    if(!ans.length)return;if(ans.length<shortest){shortest=ans.length;selected=i;choices=ans;}
   }
   const bit=1<<selected,remaining=rem^bit;
   for(const r of choices){let changed=0,bad=false;for(let z=r&remaining;z;z&=z-1){let b=z&-z,i=31-Math.clz32(b);if(need[i]&bit){bad=true;break;}if(allow[i]&bit){allow[i]^=bit;changed|=b;}}
    if(!bad){R[selected]=r;go(remaining,sum+C[pop[r]]);}for(let z=changed;z;z&=z-1)allow[31-Math.clz32(z&-z)]|=bit;
   }
 }
 go(F,0);return {nodes,count};
}
function prepareLift(M){
 const n=M.n,T=M.T,N=1<<n,blocks=Math.ceil(T.length/32),badO=new Int32Array(N*blocks);
 const made=new Uint8Array(N);
 function init(o){if(made[o])return;made[o]=1;const off=o*blocks;for(let k=0;k<T.length;k++)if(M.pop[o&T[k]]<2)badO[off+(k>>5)]|=1<<(k&31);}
 return {...M,blocks,badO,init};
}
function lift(M,R,H,stats,record,targetE=171,targetH=11,minSigned=36){
 const {n,N,F,pop,T,degree,C,blocks,badO}=M,E=T.length,newH=targetH-H,uncost=C[n]-(targetE-E)-newH;
 if(targetE-E-newH<minSigned)return;
 if(newH<0||newH>6)throw Error('new hole budget');
 const has=new Uint8Array(N);T.forEach(t=>has[t]=1);const oldH=[],hDegree=new Int8Array(n),D=R.map(z=>pop[z]),oldA=D.reduce((a,b)=>a+b,0);
 for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
  const t=1<<a|1<<b|1<<c;if(has[t]||[a,b,c].some(v=>(R[v]&(t^(1<<v)))===(t^(1<<v))))continue;
  oldH.push(t);hDegree[a]++;hDegree[b]++;hDegree[c]++;
 }if(oldH.length!==H)throw Error('wrong parent holes');
 const requirements=[[1,1,minSigned],...(M.requirements||[])];
 if(requirements.some(([a,b,v])=>a*(targetE-E)-b*newH<v))return;
 const budgets=requirements.map(([a,b,v])=>degree.map((d,i)=>a*(d+n-1)-b*hDegree[i]-v));
 const cap=degree.map((_,i)=>Math.min(...requirements.map(([a],j)=>Math.floor(budgets[j][i]/a))));
 const incomingBad=Array.from({length:n},()=>new Int32Array(blocks));
 for(let i=0;i<n;i++)for(let j=0;j<T.length;j++)if(!(T[j]>>i&1)||!(R[i]&T[j]))incomingBad[i][j>>5]|=1<<(j&31);
 const maskAll=new Int32Array(blocks).fill(-1);if(T.length%32)maskAll[blocks-1]=(1<<(T.length%32))-1;
 const deg=new Int8Array(n);
 function checkI(I,mask,sum){
  const rem=uncost-sum;if(rem<0)return;
  const k0=rem===0?0:Math.floor((1+Math.sqrt(1+8*rem))/2),end=rem===0?1:k0;
  if(C[k0]!==rem)return;
  for(let k=k0;k<=end;k++){
   if(M.maxOut!==undefined&&k>M.maxOut)continue;
   let can=F^I;for(let j=0;j<n;j++)if(deg[j]+k-1>cap[j])can&=~(1<<j);
   if(pop[can]<k)continue;
   function pick(pool,need,O){
    if(!need){
     stats.degreeChoices++;M.init(O);
     const uncovered=[];
     for(let b=0;b<blocks;b++)for(let bits=(badO[O*blocks+b]&mask[b])>>>0;bits;bits=(bits&(bits-1))>>>0)uncovered.push(T[32*b+31-Math.clz32(bits&-bits)]);
     if(!newH){if(!uncovered.length){stats.legal++;record({I,O,Holes:[],oldH,A:oldA+pop[I]+k});}return;}
     const allowance=cap.map((_,i)=>Math.min(...requirements.map(([a,b],j)=>Math.floor((budgets[j][i]-a*(deg[i]+(O>>i&1)*(k-1)))/(a+b)))));
     if(allowance.reduce((s,a)=>s+Math.min(a,newH),0)<2*newH)return;
     const pairs=[],index=new Int16Array(N).fill(-1);for(let a=0;a<n;a++)if(allowance[a])for(let b=0;b<a;b++)if(allowance[b]){
      const p=(1<<a)|(1<<b);if((O&p)===p||((I>>a&1)&&(R[a]>>b&1))||((I>>b&1)&&(R[b]>>a&1)))continue;index[p]=pairs.length;pairs.push([p,a,b]);}
     const used=new Uint8Array(pairs.length),picked=[];
     function cover(left,first,free){
      if(!left){if(!free.length){stats.legal++;record({I,O,Holes:picked.slice(),oldH,A:oldA+pop[I]+k});}return;}
      let options=null;
      if(free.length){const occupied=new Uint8Array(pairs.length);let packing=0;for(const t of free){let list=[],disjoint=true;for(let bits=t;bits;bits&=bits-1){const id=index[t^(bits&-bits)];if(id<0||used[id])continue;const d=pairs[id];if(allowance[d[1]]&&allowance[d[2]]){list.push(id);if(occupied[id])disjoint=false;}}if(!list.length)return;if(disjoint){if(++packing>left)return;for(const id of list)occupied[id]=1;}if(!options||list.length<options.length)options=list;}}
      else{options=[];for(let id=first;id<pairs.length;id++)if(!used[id])options.push(id);}
      const banned=[];
      for(const id of options){const [p,a,b]=pairs[id];if(used[id]||!allowance[a]||!allowance[b])continue;
        used[id]=1;picked.push(p);allowance[a]--;allowance[b]--;
        cover(left-1,free.length?0:id+1,free.filter(t=>(p&t)!==p));
        allowance[a]++;allowance[b]++;picked.pop();banned.push(id);
      }
      for(const id of banned)used[id]=0;
     }
     cover(newH,0,uncovered);return;
    }
    if(pop[pool]<need)return;for(let z=pool;z;z&=z-1){if(pop[z]<need)break;const b=z&-z;pick(z^b,need-1,O|b);}
   }
   pick(can,k,0);
  }
 }
 function chooseI(start,I,sum,bad){
  checkI(I,bad,sum);
  for(let j=start;j<n;j++){
   const ns=sum+D[j];if(ns>uncost || M.maxOut!==undefined&&D[j]>=M.maxOut)continue;
   deg[j]+=D[j];let good=deg[j]<=cap[j];for(let z=R[j];z;z&=z-1){const x=31-Math.clz32(z&-z);deg[x]++;if(deg[x]>cap[x])good=false;}
   if(good){const nb=new Int32Array(blocks);for(let g=0;g<blocks;g++)nb[g]=bad[g]&incomingBad[j][g];chooseI(j+1,I|(1<<j),ns,nb);}
   deg[j]-=D[j];for(let z=R[j];z;z&=z-1)deg[31-Math.clz32(z&-z)]--;
  }
 }
 if(cap.some(x=>x<0))return;chooseI(0,0,0,maskAll);
}
function restore(R,w,n){return {rows:[...R.map((r,i)=>r+(((w.I>>i)&1)<<n)),w.O],holes:[...w.oldH,...w.Holes.map(p=>p+(1<<n))]};}
function ordinaryWord(n,rows,holes){const hs=new Set(holes);let word='';for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const t=(1<<a)|(1<<b)|(1<<c),fork=[a,b,c].some(j=>(rows[j]&t)===(t^(1<<j)));if(fork&&hs.has(t))throw Error('fork/hole collision');word+=(!fork&&!hs.has(t))?'1':'0';}return word;}
function chunk(W,D,targets,E0,h0){const seen=new Map,first=Object.fromEntries(targets.map(h=>[h,{degreeChoices:0,legal:0}])),last=Object.fromEntries(targets.map(h=>[h,{degreeChoices:0,legal:0}])),examples=[];let mm=-1,M;
 for(const [i,...R] of D){if(i!==mm){M=prepareLift(model(11,W[i]));mm=i;}for(const h of targets){
  M.requirements=[[2,1,264-h-(2*E0-h0)],[1,0,28]];
  lift(M,R,h0,first[h],w=>{const r=restore(R,w,11),key=r.rows.join(',')+'/'+r.holes.sort((a,b)=>a-b).join(',');if(seen.has(key))return;seen.set(key,h);
   const p=prepareLift(model(12,ordinaryWord(12,r.rows,r.holes)));if(p.T.length!==132||r.holes.length!==h)throw Error('bad child');p.requirements=[[1,0,39]];
   lift(p,r.rows,h,last[h],v=>examples.push({rows:r.rows,holes:r.holes,I:v.I,O:v.O,added:v.Holes}),171,11,36);
  },132,h,132-h-95);
 }}
 return {directions:D.length,first,last,distinct:[...seen.values()].reduce((o,h)=>(o[h]=(o[h]||0)+1,o),{}),examples};}
function highBalanced(W,e,h,begin,end){
 const summaries={},counts={parents:end-begin,eligibleParents:0,orientations:0,orientationNodes:0},distinct=new Set,examples=[];
 const types=[];for(const [a,b] of [[0,0],[0,1],[1,1]]){let ha=2+2*a,hb=2+2*b,ell=h-14+ha+hb,c=e-217+(46+a)+(46+b);if(ell>=0&&ell<=Math.min(ha,hb)&&c>=0&&c+ell<=12)types.push({a,b,ell,c});}
 for(let i=begin;i<end;i++){const M=prepareLift(model(12,W[i]));M.maxOut=6;
  const g=split(M,h,h,(R,H)=>{counts.orientations++;const uH=Array(12).fill(0),old=new Set(M.T);for(let a=0;a<12;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){const v=1<<a|1<<b|1<<c;if(!old.has(v)&&[a,b,c].every(j=>(R[j]&(v^(1<<j)))!==(v^(1<<j))))for(const j of [a,b,c])uH[j]++;}if(uH.every(h=>!(h%2)))return;counts.markedOrientations=(counts.markedOrientations||0)+1;
   for(const t of types){if(t.a!==0||t.b!==1)continue;let {a,b,ell,c}=t,lab=a+'/'+b,st=summaries[lab]??={first:{degreeChoices:0,legal:0},second:{degreeChoices:0,legal:0},marked:0,firstCompatible:0,secondUnique:0};let E13=171-b,H13=12-2*b;
    M.requirements=[[2,1,330-(2*e-h)],[1,0,36]];
    lift(M,R,H,st.first,w=>{const p=restore(R,w,12);const hd=p.rows.map((_,j)=>p.holes.reduce((z,x)=>z+(x>>j&1),0));
      if(hd.some(z=>z>4)||hd.filter(z=>z>2).length>7-b)return;
      const dkey=a+'/'+b+'/'+p.rows.join(',')+'/'+p.holes.sort((x,y)=>x-y).join(',');if(distinct.has(dkey))return;distinct.add(dkey);st.firstCompatible++;
      const G=prepareLift(model(13,ordinaryWord(13,p.rows,p.holes)));G.maxOut=6;G.requirements=[[2,1,90]];
      lift(G,p.rows,H13,st.second,s=>{const z=restore(p.rows,s,13),hdeg=z.rows.map((_,j)=>z.holes.reduce((q,x)=>q+(x>>j&1),0));if(hdeg.every(d=>d===2||d===4)&&hdeg[13]===2+2*b&&hdeg[12]===2+2*a){st.marked++;if(examples.length<50)examples.push(z);}},217,14,43);
    },E13,H13,E13-H13-124);
   }
  });counts.orientationNodes+=g.nodes;counts.eligibleParents+=Number(g.count>0);
 }return {oldE:e,oldH:h,counts,types,summaries,examples};
}