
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

function makeModel(n,w){
 const F=(1<<n)-1,G=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>F&~(1<<i)&~(1<<j))),ord=[],degs=Array(n).fill(0);
 let s=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(w[s++]==='1'){ord.push((1<<i)|(1<<j)|(1<<k));degs[i]++;degs[j]++;degs[k]++;G[i][j]&=~(1<<k);G[i][k]&=~(1<<j);G[j][i]&=~(1<<k);G[j][k]&=~(1<<i);G[k][i]&=~(1<<j);G[k][j]&=~(1<<i);}
 if(s!==w.length)throw Error('word');
 const opts=G.map((g,i)=>{const l=[];function rec(mask,V,k){l.push([mask,k]);for(let b=V;b;b&=b-1){const t=b&-b,j=31-Math.clz32(t);rec(mask|t,(b^t)&g[j],k+1);}}rec(0,F^(1<<i),0);return l.sort((a,b)=>b[1]-a[1]);});
 return {n,F,ord,degs,opts};
}

function twoSix(M,low,numLow,emit){
 const {n,F,opts}=M;const domains=opts.map(l=>[l.filter(x=>x[1]===low).map(x=>x[0]),l.filter(x=>x[1]===5).map(x=>x[0]),l.filter(x=>x[1]===6).map(x=>x[0])]),R=Array(n).fill(0),can=domains.map((_,i)=>F^(1<<i));let flags=0,sol=0,nodes=0;
 function push(i,r,rem,callback){const changed=[];R[i]=r;for(let m=r&rem;m;m&=m-1){let j=31-Math.clz32(m&-m);if(can[j]>>i&1){can[j]^=1<<i;changed.push(j);}}callback();for(const j of changed)can[j]|=1<<i;}
 function branch(rem,lowV){nodes++;if(!rem){sol++;emit(R.slice());return;}
 let best=9e8,v=-1,L=null;for(let m=rem;m;m&=m-1){const j=31-Math.clz32(m&-m),allowed=domains[j][(lowV>>j&1)?0:1].filter(r=>(r&~can[j])===0);if(!allowed.length)return;if(allowed.length<best){best=allowed.length;v=j;L=allowed;}}
 const left=rem^(1<<v);for(const r of L)push(v,r,left,()=>branch(left,lowV));}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let left=F^(1<<i)^(1<<j);for(const a of domains[i][2])for(const b of domains[j][2]){if((a>>j&1)&&(b>>i&1))continue;flags++;
 push(i,a,left,()=>push(j,b,left,()=>{for(let u=left;u;u&=u-1){const a=u&-u;if(numLow===1)branch(left,a);else for(let w=u^a;w;w&=w-1)branch(left,a|(w&-w));}})); }}
 return {flags,sol,nodes};
}
function oneSix(M,low,numLow,emit){
 const {n,F,opts}=M;const domains=opts.map(l=>[l.filter(x=>x[1]===low).map(x=>x[0]),l.filter(x=>x[1]===5).map(x=>x[0]),l.filter(x=>x[1]===6).map(x=>x[0])]),R=Array(n).fill(0),can=domains.map((_,i)=>F^(1<<i));let flags=0,sol=0,nodes=0;
 function push(i,r,rem,callback){const changed=[];R[i]=r;for(let m=r&rem;m;m&=m-1){let j=31-Math.clz32(m&-m);if(can[j]>>i&1){can[j]^=1<<i;changed.push(j);}}callback();for(const j of changed)can[j]|=1<<i;}
 function branch(rem,lowV){nodes++;if(!rem){sol++;emit(R.slice());return;}
 let best=9e8,v=-1,L=null;for(let m=rem;m;m&=m-1){const j=31-Math.clz32(m&-m),allowed=domains[j][(lowV>>j&1)?0:1].filter(r=>(r&~can[j])===0);if(!allowed.length)return;if(allowed.length<best){best=allowed.length;v=j;L=allowed;}}
 const left=rem^(1<<v);for(const r of L)push(v,r,left,()=>branch(left,lowV));}
for(let i=0;i<n;i++)for(const r of domains[i][2]){
 const left=F^(1<<i);flags++;push(i,r,left,()=>{for(let z=left;z;z&=z-1)branch(left,z&-z);});}
 return {flags,sol,nodes};}
function blankCount(R,T){
 const n=R.length,F=(1<<n)-1,g=Array(n).fill(F),ordinary=new Uint8Array(F+1);
 for(const t of T){ordinary[t]=1;for(let z=t;z;z&=z-1){const u=z&-z,ends=t^u;if(R[31-Math.clz32(u)]&ends)continue;const a=ends&-ends,b=ends^a;g[31-Math.clz32(a)]&=~b;g[31-Math.clz32(b)]&=~a;}}
 let pair=0,triple=0,uncovered=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(g[i]>>j&1){pair++;for(let k=0;k<j;k++)if((g[i]&g[j])>>k&1){triple++;let m=(1<<i)|(1<<j)|(1<<k);if(!ordinary[m])uncovered++;}}
 return [pair,triple,uncovered];
}
function oldBlankFrontier(R,T,nb,kmin,kmax,emin,emax,emit){
 const n=15,F=32767,count=m=>{let a=0;for(;m;m&=m-1)a++;return a;},degree=R.map(count),bad=Array(n).fill(0);
 let edges=[],states=0,candidates=0,solutions=0;
 for(const t of T){let sources=0;for(let z=t;z;z&=z-1){const b=z&-z;if(R[31-Math.clz32(b)]&t)sources|=b;}
  const c=count(sources);edges.push([t,sources,c]);
  if(c===2){let a=sources&-sources,b=sources^a;bad[31-Math.clz32(a)]|=b;bad[31-Math.clz32(b)]|=a;}
  if(c===1){const a=31-Math.clz32(sources);bad[a]|=t^sources;for(let z=t^sources;z;z&=z-1)bad[31-Math.clz32(z&-z)]|=sources;}
 }
 function solve(B){
 const Oi=Array.from({length:n},(_,i)=>1<<i),free=F^B,clauses=[];let forceO=0,forceI=0;
 for(const [t,src,c] of edges){let b=src&B;
  if(c===0){if(count(t&B)>=2)return;clauses.push([t,0]);continue;}
  if(c===3){if(t===B)return;if(count(b)===2)forceI|=t^b;continue;}
  if(c===2){if(!b)continue;if(b===src)return;let a=src^b,d=t^src;
     if(B&d)forceI|=a;else Oi[31-Math.clz32(a)]|=d;continue;}
  const endpoints=t^src;if(b){if(B&endpoints)return;forceO|=endpoints;}
  else{let alt=endpoints&free;if(!alt)forceI|=src;else if(!(alt&(alt-1)))Oi[31-Math.clz32(src)]|=alt;else clauses.push([t,src]);}
 }
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(Oi[j]>>i&1)Oi[j]|=Oi[i];
 let back=Array(n).fill(0);for(let i=0;i<n;i++)for(let z=Oi[i];z;z&=z-1)back[31-Math.clz32(z&-z)]|=1<<i;
 for(let r=forceO;r;r&=r-1)forceO|=Oi[31-Math.clz32(r&-r)];for(let r=forceI;r;r&=r-1)forceI|=back[31-Math.clz32(r&-r)];
 function rec(O,I){states++;if(O&I||count(O)>7||count(I)>9)return;
  const rem=free&~(O|I);for(const [t,src] of clauses){if(!src){let m=t&(O|rem);if(!(m&(m-1)))return;}else if((O&src)&&!(t&~src&(O|rem)))return;}
  if(!rem){const k=count(O);if(k<kmin||k>kmax)return;let cost=k*(k-1)/2;for(let z=I;z;z&=z-1)cost+=degree[31-Math.clz32(z&-z)];
   let e=T.length+105-cost;if(e<emin||e>emax)return;candidates++;solutions++;emit({B,I,O,e});return;}
  let v=31-Math.clz32(rem&-rem);rec(O|Oi[v],I);rec(O,I|back[v]);
 }rec(forceO,forceI);
 }
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!(bad[i]>>j&1)){if(nb===2)solve((1<<i)|(1<<j));else for(let k=0;k<j;k++)if(!((bad[i]|bad[j])>>k&1))solve((1<<i)|(1<<j)|(1<<k));}
 return [states,candidates,solutions];
}
function forcedNeighbours(R,T,blankSize,allowedK,emin,emax,emit){
 const n=15,F=32767,pair=new Uint16Array(n*n),wrong=new Uint16Array(n),pc=x=>{let a=0;while(x){x&=x-1;a++;}return a;},D=R.map(pc),C0=[];
 for(let t of T){let src=0;for(let q=t;q;q&=q-1){let z=q&-q,p=t^z,m=p&-p,a=31-Math.clz32(m),b=31-Math.clz32(p^m),u=31-Math.clz32(z);pair[a*n+b]|=z;if(R[u]&p)src|=z;else{wrong[a]|=1<<b;wrong[b]|=1<<a;}}C0.push(src);}
 let eligible=0,num=0,matches=0;
 function test(B,in0){if(B&in0||(blankSize===3&&T.includes(B)))return;let avail=F^(B|in0);if(pc(avail)<allowedK[0])return;eligible++;for(let O=avail;;O=(O-1)&avail){
 let k=pc(O);if(k>=allowedK[0]&&k<=allowedK[1]){
 let I=F^(B|O),cost=k*(k-1)/2;for(let z=I;z;z&=z-1)cost+=D[31-Math.clz32(z&-z)];let E=T.length+105-cost;
 if(E>=emin&&E<=emax){num++;let valid=true;
 for(let j=0;j<T.length;j++){let q=T[j]&O;if(!(q&(q-1))&&!(C0[j]&I)){valid=false;break;}}if(valid){matches++;emit({B,I,O,e:E});}}
 }if(!O)break;}}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  if(wrong[i]>>j&1)continue;let B=(1<<i)|(1<<j),mandatory=pair[n*i+j];if(blankSize===2)test(B,mandatory);
  else for(let k=j+1;k<n;k++)if(!((wrong[i]|wrong[j])>>k&1))test(B|1<<k,mandatory|pair[n*i+k]|pair[n*j+k]);
 }
 return [eligible,num,matches];
}
const assert=require('node:assert/strict'),fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto');
const raw=zlib.gunzipSync(fs.readFileSync(__dirname+'/ordinary273.txt.gz'));assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),require('./prerequisites.json').sha256);
const W=raw.toString().trim().split(/\r?\n/),P=fs.readFileSync(__dirname+'/counts.tsv','utf8').trim().split(/\r?\n/).map(s=>s.split('\t').map(Number));
assert.deepEqual(blankCount([0,0,0],[]),[3,1,1]);
assert.deepEqual(blankCount([0,0,0],[7]),[0,0,0]);
assert.deepEqual(blankCount([2,4,1],[7]),[3,1,0]);
const mode=process.argv[2]||'split';assert.ok(mode==='split'||mode==='fixed');const isSplit=mode==='split';
const pairs=[0,0,0],extra=[0,0,0],h31=[0,0,0],watched=[0,0,0,0,0];
for(let j=0;j<W.length;j++){
 const m=isSplit?model(15,W[j]):makeModel(15,W[j]),T=isSplit?m.T:m.ord,v=[0,0,0,0,0];
 const zero=()=>{throw Error('unexpected extension');};
 function register(R,h){if(h===31){let a=R.reduce((s,m)=>s+m.toString(2).split('1').length-1,0);assert.equal(a,75);}v[h-27]++;
 if(h===30){const b=blankCount(R,T);for(let k=0;k<3;k++)pairs[k]+=b[k];assert.equal(b[2],0);
   const z=isSplit?forcedNeighbours(R,T,2,[5,6],329,330,zero):oldBlankFrontier(R,T,2,5,6,329,330,zero);for(let k=0;k<3;k++)extra[k]+=z[k];}
 else if(h===31){const b=blankCount(R,T);if(b[2]){h31[0]++;h31[1]+=b[2];const z=isSplit?forcedNeighbours(R,T,3,[4,6],332,334,zero):oldBlankFrontier(R,T,3,4,6,332,334,zero);assert.equal(z[2],0);h31[2]+=z[0];}}
 }
 if(isSplit){split(m,27,30,register);split(m,31,31,register);assert.deepEqual(v,P[j]);}
 else{twoSix(m,3,1,R=>register(R,29));twoSix(m,4,2,R=>register(R,30));oneSix(m,4,1,R=>register(R,31));assert.deepEqual(v.slice(2),P[j].slice(2));}
 for(let k=0;k<5;k++)watched[k]+=v[k];
}
assert.deepEqual(pairs,[3866108,218066,0]);assert.deepEqual(extra,isSplit?[786198,322548,0]:[3866108,0,0]);assert.deepEqual(h31,isSplit?[3397,3397,0]:[3397,3397,3397]);
console.log(JSON.stringify({mode,ordinaryParents:W.length,counts:watched,oldBlankGraph:pairs,twoBlankFirstTests:extra,threeBlankFirstTests:h31}));