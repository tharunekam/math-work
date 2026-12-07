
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
   const ns=sum+D[j];if(ns>uncost)continue;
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

function independentOne(word,R,H,E,hT,sT,gT,oT,maxD=6){
 const n=R.length,N=1<<n,F=N-1,pop=new Uint8Array(N);for(let m=1;m<N;m++)pop[m]=1+pop[m&(m-1)];
 const old=[],oh=[],ordDeg=Array(n).fill(0),hDeg=Array(n).fill(0),oldArcD=R.map(m=>pop[m]),pairs=[];let c=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairs.push((1<<a)|(1<<b));for(let j=b+1;j<n;j++){
 const mask=(1<<a)|(1<<b)|(1<<j);if(word[c++]==='1'){old.push(mask);for(const u of [a,b,j])ordDeg[u]++;}else if([a,b,j].every(u=>(R[u]&(mask^(1<<u)))!==(mask^(1<<u)))){oh.push(mask);for(const u of [a,b,j])hDeg[u]++;}}}
 if(oh.length!==H||c!==word.length)throw Error('input mismatch');
 const D=E-old.length,L=hT-H,tar=n*(n-1)/2-D-L;
 if(D<oT||D-L<sT||2*D-L<gT||oldArcD.some(d=>d>maxD))return {choices:0,legal:0};
 const cap=ordDeg.map((q,i)=>Math.min(q+n-1-oT,q+n-1-hDeg[i]-sT,Math.floor((2*(q+n-1)-hDeg[i]-gT)/2)));
 const cost=new Uint8Array(N),exact=Array.from({length:tar+1},()=>[]);for(let k=0;k<=maxD;k++){const f=k*(k-1)/2;if(f<=tar)exact[f].push(k);}
 const inForbidden=oldArcD.reduce((m,d,i)=>m+(d===maxD?1<<i:0),0);
 let legal=0,choices=0;const opts={};
 for(let I=0;I<N;I++){
  if(I){const bit=I&-I;cost[I]=cost[I^bit]+oldArcD[31-Math.clz32(bit)];}
  if((I&inForbidden)||cost[I]>tar||!exact[tar-cost[I]].length)continue;
  const spent=oldArcD.map((d,j)=>((I>>j)&1)*d);
  for(let u=0;u<n;u++)if(I>>u&1)for(let i=0;i<n;i++)spent[i]+=(R[u]>>i)&1;
  if(spent.some((z,i)=>z>cap[i]))continue;
  for(const k of exact[tar-cost[I]]){
   let allowed=F^I;for(let i=0;i<n;i++)if(spent[i]+k-1>cap[i])allowed&=~(1<<i);
   if(pop[allowed]<k)continue;
   const key=allowed*16+k;let subset=opts[key];
   if(!subset){subset=[];for(let m=allowed;;m=(m-1)&allowed){if(pop[m]===k)subset.push(m);if(!m)break;}opts[key]=subset;}
   for(const O of subset){
    choices++;const allowance=ordDeg.map((v,i)=>{const tmp=v+n-1-spent[i]-(O>>i&1)*(k-1);return Math.min(tmp-oT,Math.floor((tmp-hDeg[i]-sT)/2),Math.floor((2*tmp-hDeg[i]-gT)/3));});
    if(allowance.reduce((s,q)=>s+Math.min(q,L),0)<2*L)continue;
    const edges=new Uint8Array(N);for(const edge of pairs){const a=31-Math.clz32(edge&-edge),b=31-Math.clz32(edge^(edge&-edge));
     edges[edge]=Number((edge&O)!==edge&&(!((I>>a)&1)||!(R[a]>>b&1))&&(!((I>>b)&1)||!(R[b]>>a&1)));}
    const uncovered=[];for(const t of old){const ab=t&-t,r=t^ab,bb=r&-r,cc=r^bb;if(edges[ab|bb]&&edges[ab|cc]&&edges[bb|cc])uncovered.push(t);}
    const usable=pairs.filter(x=>edges[x]&&allowance[31-Math.clz32(x&-x)]>0&&allowance[31-Math.clz32(x^(x&-x))]>0);
    const cover=Array(L);function choose(p,left){if(!left){if(uncovered.every(t=>cover.some(x=>(x&t)===x)))legal++;return;}
      if(uncovered.some(t=>!cover.slice(0,L-left).some(x=>(x&t)===x)&&!usable.slice(p).some(x=>(x&t)===x)))return;
      for(let j=p;j<=usable.length-left;j++){const x=usable[j],i=31-Math.clz32(x&-x),v=31-Math.clz32(x^(x&-x));if(allowance[i]<=0||allowance[v]<=0)continue;
       allowance[i]--;allowance[v]--;cover[L-left]=x;choose(j+1,left-1);allowance[i]++;allowance[v]++;}}
    choose(0,L);
   }
  }
 }return {choices,legal};
}
function directUv(W,E,hs){
 const sums=Object.fromEntries(hs.map(h=>[h,{parents:0,directions:0,first:0,degreeChoices:0,odd:0,secondChoices:0,secondLegal:0}]));
 for(const w of W){const M=prepareLift(model(11,w));for(const h of hs){const st=sums[h]; M.requirements=[[2,1,256-(2*E-h)]];
 const q=split(M,h,h,R=>{st.directions++;const out={legal:0,degreeChoices:0};lift(M,R,h,out,s=>{const z=restore(R,s,11),hd=z.rows.map((_,i)=>z.holes.reduce((v,m)=>v+(m>>i&1),0));if(!hd.some(d=>d%2))return;st.odd++;
 const u=ordinaryWord(12,z.rows,z.holes),a=independentOne(u,z.rows,8,170,10,36,74,36);st.secondChoices+=a.choices;st.secondLegal+=a.legal;
 },132,8,29);st.first+=out.legal;st.degreeChoices+=out.degreeChoices;});st.parents+=Number(q.count>0);
 }}return sums;
}