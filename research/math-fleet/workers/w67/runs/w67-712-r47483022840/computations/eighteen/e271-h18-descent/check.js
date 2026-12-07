
function model12(word){
 const n=12,N=1<<12,F=N-1,pop=new Uint8Array(N);for(let i=1;i<N;i++)pop[i]=1+pop[i&(i-1)];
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
function exact12(M,minH,maxH,record){
 const {n,N,F,pop,G,T,degree,options,C}=M,lo=220-T.length-maxH,hi=220-T.length-minH;
 const cache=options.map(()=>new Int8Array(N).fill(-1)),allowed=options.map((_,i)=>F^(1<<i)),R=new Int32Array(n);
 let count=0,nodes=0;
 function max(i){
  const a=allowed[i],cached=cache[i][a];if(cached>=0)return cached;
  for(const m of options[i])if(!(m&~a))return cache[i][a]=pop[m];throw Error('zero row missing');
 }
 function rec(remaining,sum){
  nodes++;if(sum>hi)return;if(!remaining){if(sum>=lo){record(R,220-T.length-sum);count++;}return;}
  let cap=sum;for(let bm=remaining;bm;bm&=bm-1)cap+=C[max(31-Math.clz32(bm&-bm))];if(cap<lo)return;
  let select=-1,short=1e7,lower=0;
  for(let bm=remaining;bm;bm&=bm-1){const i=31-Math.clz32(bm&-bm),req=lo-cap+C[max(i)];
   let q=0;for(const z of options[i]){const v=C[pop[z]];if(v<req)break;if(v+sum>hi||z&~allowed[i])continue;if(++q>=short)break;}
   if(q<short){select=i;short=q;lower=req;}if(!short)return;
  }
  const b=1<<select,next=remaining^b;for(const z of options[select]){const f=C[pop[z]];if(f<lower)break;if(f+sum>hi||z&~allowed[select])continue;
   R[select]=z;let ch=0;for(let m=z&next;m;m&=m-1){const bit=m&-m,j=31-Math.clz32(bit);if(allowed[j]&b){allowed[j]^=b;ch|=bit;}}
   rec(next,sum+f);for(let m=ch;m;m&=m-1)allowed[31-Math.clz32(m&-m)]|=b;
  }
 }
 rec(F,0);return {nodes,count};
}
function split12(M,minimumH,maximumH,emit){
 const {n,N,F,pop,options,C,T}=M,lo=220-T.length-maximumH,hi=220-T.length-minimumH;
 const allow=options.map((_,i)=>F^(1<<i)),need=Array(n).fill(0),R=Array(n).fill(0),cache=options.map(()=>new Map);
 const lookup=(i,a,b)=>{const key=a+b*4096;let m=cache[i].get(key);if(m!==undefined)return m;
   for(const v of options[i])if(!(v&~a)&&(v&b)===b){cache[i].set(key,v);return v;}cache[i].set(key,-1);return -1;};
 let nodes=0,count=0;function go(rem,sum){
   nodes++;if(sum>hi)return;if(!rem){if(sum>=lo){emit(R,220-T.length-sum);count++;}return;}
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
function extend12(M,R,H,stats,record,targetE=171,targetH=11,minSigned=36){
 const {n,N,F,pop,T,degree,C,blocks,badO}=M,E=T.length,newH=targetH-H,uncost=66-(targetE-E)-newH;
 if(targetE-E-newH<minSigned)return;
 if(newH<0||newH>1)throw Error('only zero/one new hole');
 const has=new Uint8Array(N);T.forEach(t=>has[t]=1);const oldH=[],hDegree=new Int8Array(n),D=R.map(z=>pop[z]),oldA=D.reduce((a,b)=>a+b,0);
 for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
  const t=1<<a|1<<b|1<<c;if(has[t]||[a,b,c].some(v=>(R[v]&(t^(1<<v)))===(t^(1<<v))))continue;
  oldH.push(t);hDegree[a]++;hDegree[b]++;hDegree[c]++;
 }if(oldH.length!==H)throw Error('wrong parent holes');
 const cap=degree.map((d,i)=>d-hDegree[i]+11-minSigned);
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
     let intersect=F,some=false;for(let b=0;b<blocks;b++){
      let rr=(badO[O*blocks+b]&mask[b])>>>0;
      if(!newH&&rr)return;
      for(;rr;rr=(rr&(rr-1))>>>0){some=true;const idx=(b<<5)+(31-Math.clz32(rr&-rr));intersect&=T[idx];if(pop[intersect]<2)return;}
     }
     if(!newH){stats.legal++;record({I,O,Hole:0,oldH,A:oldA+pop[I]+k});return;}
     for(let a=0;a<n;a++)if(intersect>>a&1)for(let b=0;b<a;b++)if(intersect>>b&1){
      const pair=(1<<a)|(1<<b);if((O&pair)===pair||(I>>a&1)&&(R[a]>>b&1)||(I>>b&1)&&(R[b]>>a&1))continue;
      if(deg[a]+(O>>a&1)*(k-1)+2>cap[a]||deg[b]+(O>>b&1)*(k-1)+2>cap[b])continue;
      stats.legal++;record({I,O,Hole:pair,oldH,A:oldA+pop[I]+k});
     }return;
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
function replayDirect(M,R,H,stats,record,targetE=171,targetH=11,floor=36){
 const n=12,{N,pop,T}=M,all=N-1,ord=new Set(T),hdeg=Array(n).fill(0),oldH=[];
 for(let u=0;u<n;u++)for(let v=0;v<u;v++)for(let w=0;w<v;w++){
   const t=(1<<u)|(1<<v)|(1<<w);if(ord.has(t))continue;
   if([u,v,w].every(i=>(R[i]&t)!==(t^(1<<i)))){oldH.push(t);for(const j of [u,v,w])hdeg[j]++;}
 }
 if(oldH.length!==H)throw Error('bad old direction');
 const nh=targetH-H, degree=targetE-T.length;
 if(nh<0||nh>1)throw Error('new hole budget');
 if(degree-nh<floor)return;
 const row=R.map(x=>pop[x]),oldArc=row.reduce((x,y)=>x+y,0), subsets=Array.from({length:n+1},()=>[]);
 for(let z=0;z<N;z++)subsets[pop[z]].push(z);
 let left=66-degree-nh;const inCost=new Int8Array(N);
 for(let z=1;z<N;z++){const b=z&-z;inCost[z]=inCost[z^b]+row[31-Math.clz32(b)];}
 for(let I=0;I<N;I++){const need=left-inCost[I];if(need<0)continue;
  const remaining=[];for(let k=0;k<=n-pop[I];k++)if(k*(k-1)/2===need)remaining.push(k);if(!remaining.length)continue;
  let links=Array.from({length:n},(_,i)=>all^(1<<i));for(let k=0;k<n;k++)if((I>>k)&1){links[k]&=~R[k];for(let c=R[k];c;c&=c-1)links[31-Math.clz32(c&-c)]&=~(1<<k);}
  const base=links.map((l,i)=>M.degree[i]-hdeg[i]+pop[l]);if(base.some(x=>x<floor))continue;
  for(const k of remaining)for(const O of subsets[k]){if(O&I)continue;let ok=true;for(let z=O;z;z&=z-1)if(base[31-Math.clz32(z&-z)]-k+1<floor){ok=false;break;}if(!ok)continue;stats.degreeChoices++;
   let link=Array.from(links);for(let z=O;z;z&=z-1)link[31-Math.clz32(z&-z)]&=~O;
   const uncovered=[];for(const t of T){const a=t&-t,b=(t^a)&-(t^a),c=t^a^b,i=31-Math.clz32(a),j=31-Math.clz32(b);if((link[i]&(b|c))===(b|c)&&(link[j]&c)){uncovered.push(t);if(nh===0)break;}}
   if(!nh){if(!uncovered.length){stats.legal++;record({I,O,Hole:0,oldH,A:oldArc+pop[I]+k});}continue;}
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){if(!(link[i]>>j&1)||base[i]-(O>>i&1)*(k-1)-2<floor||base[j]-(O>>j&1)*(k-1)-2<floor)continue;
    const p=(1<<i)|(1<<j);if(uncovered.every(t=>(t&p)===p)){stats.legal++;record({I,O,Hole:p,oldH,A:oldArc+pop[I]+k});}
   }
  }
 }
}const fs = require('node:fs');
const {gunzipSync} = require('node:zlib');
const root = __dirname + '/';
const e133 = gunzipSync(fs.readFileSync(root + 'e133-h11.txt.gz')).toString().trim().split(/\r?\n/);
const high = JSON.parse(gunzipSync(fs.readFileSync(root + 'ordinary12-high.json.gz')).toString());
const words = {...high, s12e133:e133};
const result = {};
function unpack(item) {
  if (typeof item === 'string') return item;
  const triples = new Set(item);
  let str = '';
  for (let i=0;i<12;i++) for (let j=i+1;j<12;j++) for (let k=j+1;k<12;k++) {
    str += triples.has((1<<i)|(1<<j)|(1<<k)) ? '1' : '0';
  }
  return str;
}
for (const [label, entries] of Object.entries(words)) {
  const total = {parents:entries.length, nodes:0, directions:0, byH:{}, degreeChoices:0, legal:0};
  const pairs=[];
  for(let i=0;i<entries.length;i++) {
    const M=prepareLift(model12(unpack(entries[i]))), primary={degreeChoices:0,legal:0}, raw={degreeChoices:0,legal:0};
    const s=split12(M,label==='s12e133'?10:0,11,(row,h)=>{
      total.byH[h]=(total.byH[h]||0)+1;
      extend12(M,row,h,primary,()=>{});
      replayDirect(M,row,h,raw,()=>{});
    });
    if(primary.degreeChoices!==raw.degreeChoices||primary.legal!==raw.legal) throw Error('per-parent disagreement: '+label+' '+i);
    total.nodes+=s.nodes;total.directions+=s.count;total.degreeChoices+=primary.degreeChoices;total.legal+=primary.legal;
  }
  result[label]=total;
}
const controls=[];
for(const [e,h,expected] of [[66,220,86016],[66,219,3072],[67,219,0]]) {
  const M=prepareLift(model12('1'+'0'.repeat(219))), R=Array(12).fill(0), first={degreeChoices:0,legal:0},second={degreeChoices:0,legal:0};
  extend12(M,R,219,first,()=>{},e,h,-300);replayDirect(M,R,219,second,()=>{},e,h,-300);
  if(first.legal!==expected||second.legal!==expected||first.degreeChoices!==second.degreeChoices)throw Error('toy control');
  controls.push([e,h,first,expected]);
}
const got={result,controls};
const expected=JSON.parse(fs.readFileSync(root+'receipt.json','utf8'));
require('node:assert/strict').deepEqual(got,expected);
process.stdout.write(JSON.stringify(got,null,2)+'\n');
