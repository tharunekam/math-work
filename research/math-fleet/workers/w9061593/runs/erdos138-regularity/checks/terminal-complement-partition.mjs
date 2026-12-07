// Nested genuine support partitions. Zero sites participate in score before lift cuts.
const mod=(a,p)=>(a%p+p)%p;
let runs=0, originals=0, terminalWraps=0, complementPieces=0, signedTests=0;
for(let seed=0;seed<36;seed++){
 const p=1009,M=300,p1=67,K1=24,p2=23,K2=8;
 const hosts=Array.from({length:p},(_,x)=>x>0&&x<=M?x:null);
 const pieces=[];
 function grid(src,step,side,st) {
  const blocks=[];
  for(let j=0;j<src.length;j+=side){const out=[];
   for(let i=0;i<side&&j+i<src.length;i++)out.push(src[mod(st+(j+i)*step,src.length)]);
   blocks.push(out);
  }return blocks;
 }
 function split(seq,cert){
  let arr=[],dif=null;
  const flush=()=>{if(arr.length){pieces.push({arr,cert});if(!cert)complementPieces++;}arr=[];dif=null;};
  for(const x of seq){
   if(x===null){flush();continue;}
   if(arr.length){const d=x-arr[arr.length-1];if(dif!==null&&dif!==d)flush();if(arr.length)dif=d;}
   arr.push(x);
  }flush();
 }
 const outer=grid(hosts,1+seed%4,K1,seed*43);
 for(const [j,a] of outer.entries()){
  if(j%3===0||a.length<K1){split(a,false);continue;}
  const child=a.concat(Array(p1-K1).fill(null));const grid2=grid(child,1,K2,seed+5*j);
  for(const [k,b] of grid2.entries()){
   if(k%4===0||b.length<K2){split(b,false);continue;}
   const g=b.concat(Array(p2-K2).fill(null)),l=7+(j+k+seed)%15;
   const v=1+((3*j+5*k+7*seed)%(p2-1)),H=Math.ceil(Math.sqrt(l));
   let r=1;while(r<=H&&Math.min(mod(r*v,p2),p2-mod(r*v,p2))>p2/H)r++;
   if(r>H)throw Error('Dirichlet');
   const starts=grid(Array.from({length:p2},(_,i)=>i),v,l,j+seed);
   for(const seq of starts){
    for(let off=0;off<r;off++)for(let t=off;t<seq.length;t+=H*r){
     const ids=[];for(let i=t;i<seq.length&&ids.length<H;i+=r)ids.push(seq[i]);
     const signed=mod(r*v,p2)<=p2/2?mod(r*v,p2):mod(r*v,p2)-p2;
     const cuts=[[]];for(const x of ids){const a=cuts.at(-1);if(a.length&&x-a.at(-1)!==signed){terminalWraps++;cuts.push([]);}cuts.at(-1).push(x);}
     for(const q of cuts)split(q.map(x=>g[x]),seq.length===l);
    }
   }
  }
 }
 const all=pieces.flatMap(P=>P.arr);if(all.length!==M||new Set(all).size!==M)throw Error('ordinary support');
 const red=x=>(x*x+3*x+seed)%17<8;const R=all.filter(red).length;
 let pos=0,neg=0;
 for(const {arr} of pieces){if(arr.length>2&&!arr.slice(2).every((x,i)=>x-arr[i+1]===arr[1]-arr[0]))throw Error('not ordinary AP');
  const v=M*arr.filter(red).length-R*arr.length;if(v>0)pos+=v;else neg-=v;}
 if(pos!==neg)throw Error('empirical balancing');
 originals+=all.length;signedTests+=pieces.length;runs++;
}
console.log(JSON.stringify({runs,originals,terminalWraps,complementPieces,signedTests}));