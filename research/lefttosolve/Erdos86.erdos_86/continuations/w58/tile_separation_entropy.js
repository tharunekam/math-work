"use strict";
// Rebuilds the complete seven-dimensional admissible partition census starting from Q5.
function census(n,cut=0){
const N=1<<n,ALL=(1n<<BigInt(N))-1n,boxes=[],sites=Array.from({length:N},()=>[]);function pc(x){let k=0;while(x){x&=x-1;k++;}return k;}
for(let axes=0;axes<N;axes++)for(let v=0;v<N;v++)if((v&~axes)===0){let mask=0n;for(let x=0;x<N;x++)if((x&axes)===v)mask|=1n<<BigInt(x);let d=pc(axes),id=boxes.length;boxes.push({axes,v,mask,edges:d*(1<<(n-d)),d});for(let x=0;x<N;x++)if((x&axes)===v)sites[x].push(id);}
const labels=[];const conflict=boxes.map(a=>boxes.map(b=>(a.mask&b.mask)!==0n||pc((a.v^b.v)&a.axes&b.axes)===2)),avail=Array(boxes.length).fill(0),count={};let nodes=0,best=0,total=0,rep=[];
function rec(left,stack,deg,leftN){nodes++;if(!left){labels.push({ids:stack.slice().sort((i,j)=>i-j),deg});total++;count[deg]=(count[deg]||0)+1;if(deg>best){best=deg;rep=[...stack];}return}if(deg+leftN*n<cut)return;let small=null;for(let x=0;x<N;x++)if((left>>BigInt(x))&1n){let poss=sites[x].filter(k=>!avail[k]);if(!poss.length)return;if(small===null||poss.length<small.length)small=poss;}for(let k of small){let b=boxes[k],block=conflict[k];for(let l=0;l<avail.length;l++)if(block[l])avail[l]++;stack.push(k);rec(left^b.mask,stack,deg+b.edges,leftN-(1<<(n-b.d)));stack.pop();for(let l=0;l<avail.length;l++)if(block[l])avail[l]--;}}
rec(ALL,[],0,N);return {labels,boxes,n,nodes,bestEdges:best/2,total,count:Object.fromEntries(Object.entries(count).map(([e,v])=>[e/2,v])),rep:rep.map(k=>[boxes[k].axes,boxes[k].v])};}


function choose(n,k){if(k>n)return 0;let c=1;for(let i=1;i<=k;i++)c=c*(n-i+1)/i;return c;}
function rankBound(n,m){let r=0;for(let k=0;k<=Math.min(n,m);k++)r+=2**k*choose(n,k);return r;}
function bits(x){let d=0;for(;x;x&=x-1)d++;return d;}
const tests={partitions:0,facets:0,integerTests:0,primeTests:0,digitTests:0,probabilityTests:0,strictHittingCases:0};
function verify(n,tiles){
 const m=tiles.length,N=2**n,vol=tiles.map(([b])=>N>>bits(b));let degrees=0;
 for(let i=0;i<m;i++)degrees+=vol[i]*bits(tiles[i][0]);
 const pairs=[];for(let i=0;i<m;i++)for(let j=0;j<i;j++)pairs.push({i,j,b:tiles[i][0]&tiles[j][0]&(tiles[i][1]^tiles[j][1])});
 const c=vol.reduce((a,w)=>a+w*w,0), axes=Array(n).fill(0);for(let i=0;i<m;i++)for(let j=0;j<n;j++)if(tiles[i][0]&(1<<j))axes[j]+=vol[i];
 const S2=axes.reduce((a,b)=>a+b*b,0),integerSeparation=pairs.reduce((s,z)=>s+2*vol[z.i]*vol[z.j]*bits(z.b),0);
 if(S2!==2*integerSeparation)throw Error('literal second moment');
 const R=n%4===0?2*n+1:n%4===1?2*n:2*n-1;
 if((S2+8*c-2*N*N)*(n+1)*R < 4*N*N*R+2*N*N*(n+1))throw Error('directional and odd-clique bound');
 tests.directionalChecks=(tests.directionalChecks||0)+1;
 const distances=new Set(pairs.map(z=>bits(z.b)));
 const integer=rankBound(n,distances.size);if(m>integer)throw Error('integer rank');tests.integerTests++;
 for(const p of [2,3,5,7]){const residues=new Set([...distances].map(u=>u%p));if(!residues.has(0)){
  if(m>rankBound(n,residues.size))throw Error('residue rank');tests.primeTests++;}}
 for(let j=1;j<8;j++)if([...distances].every(d=>d&j)){
  if(m>rankBound(n,j))throw Error('binary digit rank');tests.digitTests++;}
 for(const mask of [1,3,5]){const R=rankBound(n,mask);let collision=vol.reduce((s,b)=>s+b*b,0),bad=0;
  for(const z of pairs)if(!(bits(z.b)&mask))bad+=2*vol[z.i]*vol[z.j];
  if(R*(bad+collision)<N*N)throw Error('weighted forbidden pair');tests.probabilityTests++;}
 for(let h=0;h<N;h++){
  const bad=pairs.filter(z=>bits(z.b)%2===0);if(bad.some(z=>!(z.b&h)))continue;
  const free=n-bits(h),R=free%4===0?2*free+1:free%4===1?2*free:2*free-1;
  let average=0;for(let v=h;;v=(v-1)&h){
   let size=0;for(let i=0;i<m;i++){const [b,u]=tiles[i];if(((u^v)&h&b)!==0)continue;size++;average+=bits(b&~h)*(1<<(free-bits(b&~h)));}
   if(size>R)throw Error('conditional odd rank');tests.facets++;if(!v)break;
  }
  const fixed=tiles.reduce((s,[b],i)=>s+vol[i]*bits(b&h),0);
  if(average+fixed!==degrees||average/N>Math.log2(R)+1e-10)throw Error('conditional entropy');
  if(bad.length&&h)tests.strictHittingCases++;
 }tests.partitions++;
}
for(let n=1;n<=5;n++){const c=census(n);for(const o of c.labels)verify(n,o.ids.map(i=>[c.boxes[i].axes,c.boxes[i].v]));}
const gauss=[];
for(let n=1;n<=17;n++){
 const m=2*n;let sum=0;for(let j=0;j<=m;j++)sum+=((j*(j-1)/2)&1?-1:1)*choose(m,j);
 const sign=(n%4<2)?1:-1;if(sum!==sign*2**n)throw Error('quadratic signed sum');
 gauss.push({n,normalized:sum/2**n,bound:n%4===0?2*n+1:n%4===1?2*n:2*n-1});
}
tests.gauss=gauss;
console.log(JSON.stringify(tests,null,2));
