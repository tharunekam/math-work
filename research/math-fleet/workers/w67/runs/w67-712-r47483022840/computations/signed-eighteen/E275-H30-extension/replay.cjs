const fs=require('fs'),assert=require('node:assert/strict'),path=require('path');const words=fs.readFileSync(path.join(__dirname,'ordinary.txt'),'utf8').trim().split(/\s+/),input=require('./directions.json');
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

function twinGroups(R,T){const n=R.length,edges=new Set(T),groups=[];function same(i,j){const x=(1<<i)|(1<<j),sw=m=>{const p=m&x;return !p||p===x?m:m^x;};for(let v=0;v<n;v++)if(R[v===i?j:v===j?i:v]!==sw(R[v]))return false;return T.every(m=>edges.has(sw(m)));}for(let i=0;i<n;i++){const g=groups.find(c=>same(i,c[0]));if(g)g.push(i);else groups.push([i]);}return groups;}
function independent330(R,T){const groups=twinGroups(R,T),n=15,U=32767,need=new Map;const src=T.map(t=>{let q=0;for(let a=0;a<n;a++)if((t>>a&1)&&(R[a]&t))q|=1<<a;return q;});let touched=0,eligible=0,found=0;const v=[];for(let group of groups){let ls=[];for(let i=0;i<=group.length;i++)for(let o=0;i+o<=group.length;o++){const I=group.slice(0,i).reduce((s,j)=>s|1<<j,0),O=group.slice(i,i+o).reduce((s,j)=>s|1<<j,0);ls.push([I,O,i,o]);}v.push(ls);}
 function visit(j,I,O,ic,oc){if(380-5*ic-oc*(oc-1)/2<330)return;if(j<v.length){for(let [inm,om,i,o]of v[j])visit(j+1,I|inm,O|om,ic+i,oc+o);return;}
 const e=380-5*ic-oc*(oc-1)/2;touched++;if(!need.has(I))need.set(I,T.filter((t,j)=>!(src[j]&I)));let cap=U,missing=false;for(let t of need.get(I)){const x=t&O;if(x&(x-1))continue;missing=true;cap&=t;if(e===330||!(cap&(cap-1)))return;}if(!missing){found++;return;}
 for(let i=0;i<n;i++)if(cap>>i&1)for(let k=i+1;k<n;k++)if(cap>>k&1){let p=1<<i|1<<k;if((p&O)!==p&&!(I>>i&1&&R[i]>>k&1||I>>k&1&&R[k]>>i&1)){eligible++;found++;return;}}
 }visit(0,0,0,0,0);return {touched,eligible,found};}
let expected=require('./receipt.json'),out=[],replay=[];for(let [p,z]of input.fixed.entries()){const T=parsed(15,words[p]);for(let [j,R]of z.sol.entries()){const t=optimize273(R,T,1);auditWitness(R,T,15,30,t.witness,t.best);out.push([p,j,t.eligibleO,t.recurse,t.checked,t.best,t.witness]);}}
for(let o of input.orbits)replay.push(independent330(o.representative,parsed(15,words[o.ordinary])));assert.deepEqual(out,expected.primary);assert.deepEqual(replay,expected.secondary);console.log(JSON.stringify({directions:out.length,maximum:Math.max(...out.map(t=>t[5])),minimum:Math.min(...out.map(t=>t[5])),primaryNodes:out.reduce((s,v)=>s+v[3],0),secondaryCases:replay.reduce((s,v)=>s+v.touched,0)}));