"use strict";
const {mergePlan}=require("./tree-polynomial-search.js");
function rootHostExample(seed){
 const g=mergePlan(seed.subtree),M=g.root.w,h=seed.matchThrough;let blockWords=g.blocks.map(([w,l],i)=>{const pre='+'+seed.blockPrefixes[i],rest=Array.from({length:l-pre.length},(_,j)=>(j+pre.length)%2?'-':'+');return pre+rest.join('');});
 let bi=seed.balanceIndex,l=g.blocks[bi][1],pre='+'+seed.blockPrefixes[bi],need=l/2-Array.from(pre).filter(c=>c==='+').length;if(need<0||need>l-pre.length||l%2)throw Error('unbalanceable');blockWords[bi]=pre+'+'.repeat(need)+'-'.repeat(l-pre.length-need);
 const countBound=g.blocks.reduce((a,b)=>a*BigInt(b[1]),1n);if(countBound>=2n**52n)throw Error("subtree integer precision bound");let q=new Float64Array(M-43);q[0]=1;let done=0;for(let i=0;i<g.blocks.length;i++){const[w,len]=g.blocks[i],v=new Float64Array(q);for(let j=1;j<len;j++){const sg=blockWords[i][j]==='+'?1:-1;for(let n=0;n<=done;n++)v[n+j*w]+=sg*q[n];}done+=(len-1)*w;q=v;}
 if(done!==M-44||q.reduce((s,x)=>s+x,0)!==0)throw Error('subtree degree or Q(1)');let mass=q.reduce((s,x)=>s+Math.abs(x),0);if(!Number.isSafeInteger(mass)||mass>2**48)throw Error('bound');
 let S=new Float64Array(M-44),sum=0;for(let n=0;n<S.length;n++){sum+=q[n];S[n]=sum;}let D=new Uint8Array(45);D[0]=1;for(let w=2;w<=9;w++)for(let n=44;n>=w;n--)D[n]^=D[n-w];const offsets=Array.from(D,(x,i)=>x&&i?i:0).filter(i=>i);
 const C=new Uint8Array(S.length),A=new Int8Array(M);for(let n=0;n<M;n++){let e=0;for(let d of offsets)if(d<=n&&n-d<C.length)e^=C[n-d];if(n<C.length){let s=Math.abs(S[n]);if(n<=h){let sign=n===0?1:seed.hostPrefix[n-1]==='+'?1:-1;C[n]=e^(sign===-1?1:0);if(!(s&1)&&C[n]!==((s/2)&1))throw Error('mismatch against prescribed prefix');}else C[n]=s%2===0?(s/2)&1:0;e^=C[n];} A[n]=1-2*e;}
 let P=new Float64Array(2*M-44);for(let n=0;n<q.length;n++){let s=q[n];if(s)for(let j=0;j<M;j++)P[n+j]+=s*A[j];}
 let first=-1,maxAbs=0,even=0,odd=0;for(let i=0;i<P.length;i++){let v=P[i];if(!Number.isSafeInteger(v)||((v%4+4)%4)===2)throw Error('mod4 failure');if(Math.abs(v)%2)odd++;else even++;if(first<0&&Math.abs(v)>1)first=i;maxAbs=Math.max(maxAbs,Math.abs(v));}return{K:2*M,subtree:M,degree:P.length-1,even,odd,cofactor_l1:mass,maxAbs,firstFail:first,firstValue:P[first],prefix:[...P.slice(0,h+1)],blocks:blockWords.map(x=>x.slice(1)).concat([Array.from(A.slice(1),v=>v===1?'+':'-').join('')])};}

const seed={"subtree":[[[4,6],8],[5,[3,[2,[7,9]]]]],"matchThrough":59,"blockPrefixes":["-+","+","-+","+++++++-","-+-++-","-+-+-+-+-+-+-+-+-+-+-+-+-++-+","-++-++-++-++-++-++-","++++++++--+","","+"],"balanceIndex":6,"hostPrefix":"+++++-------+-------++++++------+++++++-+++++++----+-+-++--"};
if(require.main===module){const x=rootHostExample(seed);if(process.argv[2]==="--blocks"){console.log(JSON.stringify({tree:[1,seed.subtree],positiveIndexBlockWords:x.blocks}));}else{delete x.blocks;delete x.prefix;console.log(JSON.stringify(x));}}
module.exports={rootHostExample,seed};
