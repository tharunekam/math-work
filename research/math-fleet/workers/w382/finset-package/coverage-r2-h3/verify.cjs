function pop(n){n-=n>>>1&0x55555555;n=(n&0x33333333)+(n>>>2&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function clean(n,w){for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))return false;return true;}
function legal(n){let groups=Array.from({length:n+1},()=>[]);for(let w=0;w<2**n;w++)if(clean(n,w))groups[pop(w)].push(w);return groups;}
function parityClique(){
 const half=[legal(23),legal(22)],aps=[[],[]],cross=[];
 for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){let pair=[0,0];for(let j=0;j<4;j++){const p=a+j*d;pair[p%2]|=1<<(p>>1);}if(d%2)cross.push(pair);else aps[a%2].push(pair[a%2]);}
 let nodes=0,colors=0,leaves=0;const out=[],splits=[];
 for(let a=9;a<=14;a++){let b=23-a;if(!half[0][a]?.length||!half[1][b]?.length)continue;
 const f=half[0][a].length<=half[1][b].length?0:1,v=1-f,n=23-v,k=f?a:b,side=f?b:a,quad=Array.from({length:n},()=>[]);for(const ap of aps[v])for(let z=ap;z;z&=z-1){const bit=z&-z;quad[31-Math.clz32(bit)].push(ap^bit);}
 const start=nodes,old=out.length;
 for(const w of half[f][side]){const graph=new Int32Array(n);for(const pair of cross){if((pair[f]&w)!==pair[f])continue;const p=pair[v],lo=p&-p,hi=p^lo;graph[31-Math.clz32(lo)]|=hi;graph[31-Math.clz32(hi)]|=lo;}
 function go(need,avail,used,g){nodes++;if(pop(avail)<need)return;if(!need){let h=[0,0];h[f]=w;h[v]=used;let val=0;for(let i=0;i<45;i++)if(h[i%2]>>(i>>1)&1)val+=2**i;out.push(val);leaves++;return;}
 let possible=avail,col=0,vs=[],cs=[];while(possible){col++;let cl=possible;while(cl){const bit=cl&-cl,i=31-Math.clz32(bit);possible^=bit;cl=(cl^bit)&g[i];vs.push(i);cs.push(col);}}
 colors+=col;
 for(let j=vs.length-1;j>=0&&cs[j]>=need;j--){let i=vs[j],bit=1<<i;avail^=bit;let next=avail&~g[i];if(pop(next)<need-1)continue;const gg=g.slice();for(const triple of quad[i]){const same=used&triple,sz=pop(same),rem=triple^same;if(sz===2)next&=~rem;else if(sz===1&&(next&rem)===rem){const lo=rem&-rem,hi=rem^lo;gg[31-Math.clz32(lo)]|=hi;gg[31-Math.clz32(hi)]|=lo;}}
 if(pop(next)>=need-1)go(need-1,next,used|bit,gg);}}
 go(k,2**n-1,0,graph);}
 splits.push([a,b,f,half[f][side].length,nodes-start,out.length-old]);}out.sort((a,b)=>a-b);return{out,nodes,colors,leaves,splits};}
function clique45(which=[0,1,2],limit=1e9) {
 const by=legal(15),expected=[],splits=[],aps=[];
 for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++)aps.push([a,a+d,a+2*d,a+3*d]);
 let nodes=0,calls=0,leaves=0,colors=0,removes=0,banned=0;
 for(const f of which){const outside=Array.from({length:45},(_,i)=>i).filter(i=>i%3!==f),idx=new Map(outside.map((x,i)=>[x,i])), fc=Array.from({length:45},(_,i)=> f===i%3?(1<<(i/3|0)):0), bits=Array.from({length:45},(_,i)=>idx.has(i)?1<<idx.get(i):0),inMask=[],outMask=[], hits=0;
 for(const ap of aps){inMask.push(ap.reduce((acc,i)=>acc|fc[i],0));outMask.push(ap.reduce((acc,i)=>acc|bits[i],0));}
 for(let count=8;count<=10;count++){let countHits=0,prior=nodes;
 for(const w of by[count]){calls++;const conflicts=new Int32Array(30),triples=Array.from({length:30},()=>[]),quads=Array.from({length:30},()=>[]);
 for(let k=0;k<aps.length;k++){const m=outMask[k];if(m===0||(inMask[k]&w)!==inMask[k])continue;
 const p=pop(m);for(let u=m;u;u&=u-1){const i=31-Math.clz32(u&-u);if(p===2)conflicts[i]|=m^(1<<i);else if(p===3)triples[i].push(m^(1<<i));else if(p===4)quads[i].push(m^(1<<i));else throw Error('unexpected '+p);}}
 const start=2**30-1;
 function expand(need,available,chosen,graph){nodes++;if(nodes>limit)throw Error('limit');if(pop(available)<need)return;
  if(need===0){let v=0,all=[0,0,0];for(let i=0;i<15;i++)if(w>>i&1)v+=2**(f+3*i);all[f]=count;for(let z=chosen;z;z&=z-1){let ix=31-Math.clz32(z&-z),n=outside[ix];v+=2**n;all[n%3]++;}if(all.slice(0,f).every(n=>n<8)){expected.push(v);countHits++;}leaves++;return;}
  let left=available,nb=0,vs=[],cs=[];
  while(left){nb++;let classSet=left;while(classSet){const bit=classSet&-classSet,idx=31-Math.clz32(bit);left^=bit;classSet=(classSet^bit)&graph[idx];vs.push(idx);cs.push(nb);}}
  colors+=nb;
  for(let q=vs.length-1;q>=0;q--){if(cs[q]<need)break;
   const i=vs[q],bit=1<<i;available^=bit;let next=available&~graph[i],newg=graph.slice();
   if(pop(next)<need-1)continue;
   for(const pair of triples[i]){const held=chosen&pair;if(held!==0){next&=~pair;}else if((next&pair)===pair){const lo=pair&-pair,hi=pair^lo;newg[31-Math.clz32(lo)]|=hi;newg[31-Math.clz32(hi)]|=lo;}}
   for(const triple of quads[i]){const old=chosen&triple,pc=pop(old),remaining=triple^old;
     if(pc===2)next&=~remaining;
     else if(pc===1&&(next&remaining)===remaining){const lo=remaining&-remaining,hi=remaining^lo;newg[31-Math.clz32(lo)]|=hi;newg[31-Math.clz32(hi)]|=lo;}}
   if(pop(next)>=need-1)expand(need-1,next,chosen|bit,newg);
  }}
 expand(23-count,start,0,conflicts);
 }splits.push([f,count,by[count].length,nodes-prior,countHits]);}}
 expected.sort((a,b)=>a-b);return {nodes,calls,leaves,colors,splits,expected};}

const fs = require('node:fs');
const assert = require('node:assert/strict');
const path = require('node:path');
const input = fs.readFileSync(path.resolve(__dirname,'../reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.H3.R1.lean'),'utf8');
const catalogue = [...input.split('def catalogue : List Nat :=')[1].split('def H1 : Prop')[0].matchAll(/\d+/g)].map(x => Number(x[0]));
const parity = parityClique();
assert.deepEqual(parity.out, catalogue);
delete parity.out;
const triples=clique45();
assert.deepEqual(triples.expected, catalogue);
const residue3={nodes:triples.nodes,classes:triples.calls,leafOccurrences:triples.leaves,coverage:triples.expected.length,splits:triples.splits};
const result={catalogue:'Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.H3.R1.lean',source:'72e5412434e5918d8290e3f7976a9788a90cfd25',words:catalogue.length,parity,residue3};
assert.deepEqual(result,JSON.parse(fs.readFileSync(path.resolve(__dirname,'counts.json'),'utf8')));
console.log(JSON.stringify(result,null,2));
