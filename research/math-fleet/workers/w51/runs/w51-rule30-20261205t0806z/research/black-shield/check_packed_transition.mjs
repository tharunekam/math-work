import {readFile} from "node:fs/promises";
const packed=function packedPattern(diagram,pattern,ticks,freeWidth,block){
 if(freeWidth<8||freeWidth>18)throw Error("bounded packed width expected");
 const lanes=2**freeWidth,mask=(1n<<BigInt(lanes))-1n;
 function plane(j){const run=2**j;let p=((1n<<BigInt(run))-1n)<<BigInt(run);for(let w=j+1;w<freeWidth;w++)p|=p<<BigInt(2**w);return p;}
 const seed=Array.from({length:29},(_,j)=>j<7?((pattern>>>j)&1?mask:0n):j<7+freeWidth?plane(j-7):((block>>>(j-7-freeWidth))&1?mask:0n));
 let row=seed;for(let t=0;t<ticks;t++){const old=row;row=old.slice(0,-1).map((v,j)=>(j===0?mask:old[j-1])^(v|old[j+1]));}
 function threshold(bits,k){if(k<=0)return mask;if(k>4)return 0n;const values=[0,1,2,3,4].map(v=>v>=k?mask:0n);for(const n of diagram.nodes){const low=values[n.lo],high=values[n.hi];values.push(low^(bits[n.variable]&(high^low)));}return values[diagram.root];}
 let bad=0n;const successor=row.slice(2);
 if(ticks===9)for(let k=0;k<=4;k++)bad|=threshold(successor,k)&(mask^threshold(seed,k+1));
 else if(ticks===8)for(let k=0;k<=1;k++)bad|=(mask^threshold(seed,k+1))&threshold(successor,k+3);
 else throw Error("high delay expected");
 if(bad!==0n)throw Error("Nonzero packed violation at "+pattern+","+block);
 return lanes;
};
const [potentialPath,delayPath]=process.argv.slice(2);
if(!potentialPath||!delayPath)throw Error("Provide moving-pair-potential.json and W51BlackPairDelay.lean");
const diagram=JSON.parse(await readFile(potentialPath,"utf8")).decision_diagram;
const table=BigInt((await readFile(delayPath,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
let total=0,blocks=0;const patterns=[];
for(let p=0;p<128;p++){
 const d=Number((table>>BigInt(4*p))&15n);if(d<8)continue;
 let assignments=0;for(let b=0;b<128;b++){assignments+=packed(diagram,p,d,15,b);blocks++;}
 patterns.push({pattern:p,delay:d,assignments,zero_violation:true});total+=assignments;
}
console.log(JSON.stringify({blocks,total,patterns},null,2));
