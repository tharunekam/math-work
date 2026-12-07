const fs=require('node:fs'),zlib=require('node:zlib'),assert=require('node:assert/strict');
const words=zlib.gunzipSync(fs.readFileSync(__dirname+'/parents.gz')).toString().trim().split(/\r?\n/);
const lines=zlib.gunzipSync(fs.readFileSync(__dirname+'/directions.tsv.gz')).toString().trim().split(/\r?\n/).map(s=>s.split('\t').map(Number));
const receipts=require('./receipt.json');assert.equal(words.length,105);assert.equal(lines.length,225);
function sizes(n){const a=new Uint8Array(1<<n);for(let j=1;j<a.length;j++)a[j]=1+a[j&(j-1)];return a;}
function parsed(n,w){let i=0,a=[];for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)for(let z=y+1;z<n;z++)if(w[i++]==='1')a.push(1<<x|1<<y|1<<z);if(i!==w.length)throw Error('length');return a;}
function optimize273(R,T,maxNew=1){
 const n=15,N=32768,F=N-1,C=v=>v*(v-1)/2,pc=sizes(n),out=R.map(x=>pc[x]),A=out.reduce((a,b)=>a+b,0);
 const blocks=Math.ceil(T.length/32),elem=Array.from({length:n},()=>new Uint32Array(blocks)),covered=Array.from({length:n},()=>new Uint32Array(blocks)),pair=Array.from({length:n*n},()=>new Uint32Array(blocks));
 const membership=new Uint8Array(N);for(const [j,t] of T.entries()){
  membership[t]=1;let b=j>>5,m=1<<(j&31);
  for(let i=0;i<n;i++)if(t>>i&1){elem[i][b]|=m;if(R[i]&t)covered[i][b]|=m;for(let a=0;a<i;a++)if(t>>a&1)pair[a*n+i][b]|=m;}}
 const Igood=new Uint32Array(N*blocks),anyO=new Uint32Array(N*blocks),manyO=new Uint32Array(N*blocks),cost=new Int16Array(N);
 for(let v=1;v<N;v++){const b=v&-v,e=31-Math.clz32(b),p=v^b,off=v*blocks,old=p*blocks;cost[v]=cost[p]+out[e];
  for(let j=0;j<blocks;j++){Igood[off+j]=Igood[old+j]|covered[e][j];anyO[off+j]=anyO[old+j]|elem[e][j];manyO[off+j]=manyO[old+j]|(anyO[old+j]&elem[e][j]);}}
 const limit=new Uint32Array(blocks).fill(4294967295);if(T.length%32)limit[blocks-1]=(2**(T.length%32))-1;

 const base=F,marks=[];let eligibleO=0,recurse=0,checked=0,bySize=Array(16).fill(0),first=null;
 function possible(I,O,eligibleHoles){const off=I*blocks,at=O*blocks;let j=0,m=0;
  for(;j<blocks;j++){m=limit[j]&~(Igood[off+j]|manyO[at+j]);if(m)break;}if(!m)return {zero:true,pairs:null};
  if(!eligibleHoles)return null;const t=T[32*j+31-Math.clz32(m&-m)];let pairs=[];
  for(let x=t;x;x&=x-1){let q=t^(x&-x),lo=q&-q,a=31-Math.clz32(lo),b=31-Math.clz32(q^lo);
   if((O&q)===q)continue;
   let ok=true;const hp=pair[n*a+b];for(let u=j;u<blocks;u++)if(limit[u]&~(Igood[off+u]|manyO[at+u]|hp[u])){ok=false;break;}if(ok)pairs.push(q);}
  return pairs.length?{zero:false,pairs}:null;
 }
 let best=0,witness=null;
 for(let O=0;O<N;O++){const k=pc[O],pole=105+T.length-C(k),bound=pole-best-1;if(bound<0)continue;let can=base^O;
  if(!possible(can,O,maxNew>0))continue;eligibleO++;bySize[k]++;
  // A larger set of possibly incoming points can repair more old tetrahedra. It is only an optimistic test; actual hole pairs must also be nonfork pairs.
  function walk(todo,I,spent){recurse++;const bound=pole-best-1;if(spent>bound)return;
    const maximalI=I|todo;if(!possible(maximalI,O,maxNew>0&&spent<bound))return;
    if(!todo){checked++;const poss=possible(I,O,maxNew>0&&spent<bound);if(!poss)return;
      if(poss.zero){best=pole-spent;witness=[I,O,0];return;}
      for(const q of poss.pairs){const low=q&-q,a=31-Math.clz32(low),b=31-Math.clz32(q^low);if(!((I>>a&1)&&(R[a]>>b&1))&&!((I>>b&1)&&(R[b]>>a&1))){best=pole-spent-1;witness=[I,O,q];break;}}
      return;}
    const b=todo&-todo,rest=todo^b;walk(rest,I,spent);walk(rest,I|b,spent+out[31-Math.clz32(b)]);
  }walk(can,0,0);
 }
 return {eligibleO,recurse,checked,best,witness};
}
function thresholdTwo(R,T,maxNew=1){
 const n=15,N=32768,F=N-1,C=v=>v*(v-1)/2,pc=sizes(n),out=R.map(x=>pc[x]),A=out.reduce((a,b)=>a+b,0);
 const blocks=Math.ceil(T.length/32),elem=Array.from({length:n},()=>new Uint32Array(blocks)),covered=Array.from({length:n},()=>new Uint32Array(blocks)),pair=Array.from({length:n*n},()=>new Uint32Array(blocks));
 const membership=new Uint8Array(N);for(const [j,t] of T.entries()){
  membership[t]=1;let b=j>>5,m=1<<(j&31);
  for(let i=0;i<n;i++)if(t>>i&1){elem[i][b]|=m;if(R[i]&t)covered[i][b]|=m;for(let a=0;a<i;a++)if(t>>a&1)pair[a*n+i][b]|=m;}}
 const Igood=new Uint32Array(N*blocks),anyO=new Uint32Array(N*blocks),manyO=new Uint32Array(N*blocks),cost=new Int16Array(N);
 for(let v=1;v<N;v++){const b=v&-v,e=31-Math.clz32(b),p=v^b,off=v*blocks,old=p*blocks;cost[v]=cost[p]+out[e];
  for(let j=0;j<blocks;j++){Igood[off+j]=Igood[old+j]|covered[e][j];anyO[off+j]=anyO[old+j]|elem[e][j];manyO[off+j]=manyO[old+j]|(anyO[old+j]&elem[e][j]);}}
 const limit=new Uint32Array(blocks).fill(4294967295);if(T.length%32)limit[blocks-1]=(2**(T.length%32))-1;

 const base=F,marks=[];let eligibleO=0,recurse=0,checked=0,bySize=Array(16).fill(0),first=null;
function hit(I,O,budget,actual){
 const off=I*blocks,at=O*blocks;
 function first(p,q){for(let j=0;j<blocks;j++){let bits=limit[j]&~(Igood[off+j]|manyO[at+j]);if(p)bits&=~p[j];if(q)bits&=~q[j];if(bits)return T[j*32+31-Math.clz32(bits&-bits)];}return 0;}
 const h1=first(null,null);if(!h1)return [];if(!budget)return null;
 function entry(q){let lo=q&-q,a=31-Math.clz32(lo),b=31-Math.clz32(q^lo);if((O&q)===q)return null;
 if(actual&&(((I>>a&1)&&(R[a]>>b&1))||((I>>b&1)&&(R[b]>>a&1))))return null;return pair[a*n+b];}
 let two=null;
 for(let u=h1;u;u&=u-1){let p=h1^(u&-u),pb=entry(p);if(!pb)continue;let h2=first(pb,null);if(!h2)return [p];
 if(budget<2||two)continue;
 for(let v=h2;v;v&=v-1){let q=h2^(v&-v),qb=entry(q);if(qb&&!first(pb,qb)){two=[p,q];break;}}}
 return two;
}
 let best=328,witness=null;
 for(let O=0;O<N;O++){let pole=T.length+105-C(pc[O]),can=F^O;if(pole<=best)continue;
 function walk(todo,I,spent){recurse++;let budget=Math.min(maxNew,pole-best-1-spent);if(budget<0)return;
 let cover=hit(I|todo,O,budget,!todo);if(!cover)return;
 if(!todo){checked++;best=pole-spent-cover.length;witness=[I,O,cover];return;}
 const b=todo&-todo,rest=todo^b;walk(rest,I,spent);walk(rest,I|b,spent+out[31-Math.clz32(b)]);
 }walk(can,0,0);}
 return {recurse,checked,best,witness};
}
function auditWitness(rows,old,n,hist,mark,expected) {
  const [I,O,h]=mark, fresh=1<<n;
  if((I&O)||(h&&(h&(h-1))===0))throw Error("invalid mark");
  const R=rows.map((m,i)=>m|((I>>i&1)?fresh:0));R.push(O);
  const prior=new Set(old),edges=new Set(old);let holes=0,forks=0,sureNew=0;
  for(let a=0;a<=n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
    const b0=1<<a,b1=1<<b,b2=1<<c,t=b0|b1|b2;
    const fork=Number((R[a]&t)===(b1|b2))+Number((R[b]&t)===(b0|b2))+Number((R[c]&t)===(b0|b1));
    if(fork>1||fork&&(prior.has(t)||(a===n&&(b1|b2)===h)))throw Error("assignment collision");
    if(fork){forks++;continue;}
    if(a<n){if(!prior.has(t))holes++;}
    else if((b1|b2)===h){holes++;sureNew++;}else edges.add(t);
  }
  for(let a=0;a<=n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
    const q=(1<<a)|(1<<b)|(1<<c)|(1<<d);
    if([a,b,c,d].every(v=>edges.has(q^(1<<v))))throw Error("ordinary tetrahedron");
  }
  if(edges.size!==expected||holes!==hist+Number(h!==0)||sureNew!==Number(h!==0))throw Error("witness statistics");
  return {E:edges.size,H:holes,F:forks};
}
for(let i=0;i<lines.length;i++){const [j,...rows]=lines[i],T=parsed(15,words[j]);for(let h=0;h<=1;h++){
 const v=optimize273(rows,T,h),expected=receipts.sharp[i][h];assert.deepEqual(v,expected);
 auditWitness(rows,T,15,27,v.witness,v.best);
}const q=thresholdTwo(rows,T,2);assert.deepEqual(q,receipts.two[i]);}
console.log(JSON.stringify({directions:lines.length,maximum:[323,327],above328AtTwo:0,witnesses:2*lines.length}));
