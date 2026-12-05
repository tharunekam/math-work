// Construct r_4(n) by induction; every pruning bound comes from a shorter verified search.
import {createHash} from "node:crypto";
import {writeFileSync} from "node:fs";
function intervalCensus(n,want,caps,firstOnly,output){
 const power=Array.from({length:n},(_,i)=>2**i),seenLow=Array(n),seenHigh=Array(n),pairs=Array.from({length:n},()=>[]);
 for(let depth=0;depth<n;depth++){
   seenLow[depth]=depth<32?1<<depth:0;
   seenHigh[depth]=depth<32?0:1<<(depth-32);
   for(let step=1;2*step<=depth&&depth+step<n;step++){
     const x=depth-step,y=depth-2*step,end=depth+step;
     pairs[depth].push([((x<32?1<<x:0)|(y<32?1<<y:0)),((x>=32?1<<(x-32):0)|(y>=32?1<<(y-32):0)),end<32?1<<end:0,end>=32?1<<(end-32):0]);
   }
 }
 let nodes=0,solutions=0,witness=null;
 function visit(i,remain,lo,hi,denyLo,denyHi,m){
   nodes++;
   if(remain===0){solutions++;if(witness===null)witness=m;if(output)output(m);return firstOnly;}
   if(i===n||(i>0&&caps[n-i]<remain))return false;
   if(visit(i+1,remain,lo,hi,denyLo,denyHi,m))return true;
   if((denyLo&seenLow[i])||(denyHi&seenHigh[i]))return false;
   let d0=denyLo,d1=denyHi;
   for(const z of pairs[i])if((lo&z[0])===z[0]&&(hi&z[1])===z[1]){d0|=z[2];d1|=z[3];}
   return visit(i+1,remain-1,lo|seenLow[i],hi|seenHigh[i],d0,d1,m+power[n-1-i]);
 }
 visit(0,want,0,0,0,0,0);
 return {n,want,nodes,solutions,witness};
}
function exactCaps(max){
 const caps=[0],results=[];
 for(let n=1;n<=max;n++){
   const tested=intervalCensus(n,caps[n-1]+1,caps,true);
   caps.push(caps[n-1]+(tested.solutions?1:0));
   const witness=tested.witness??(n>1?results[n-2].attained:0);
   const m=BigInt(witness);
   if(m>=1n<<BigInt(n)||m.toString(2).split("1").length-1!==caps[n])throw Error("witness weight");
   for(let step=1n;3n*step<BigInt(n);step++)if(m&(m>>step)&(m>>(2n*step))&(m>>(3n*step)))throw Error("progression");
   results.push({...tested,maximum:caps[n],attained:witness});
 }
 return {caps,results};
}
const [mode,output]=process.argv.slice(2);
const result=exactCaps(45);
if(mode==="all"){
 result.populations=[];
 for(const k of [21,22,23,24,25]){
   const hash=createHash("sha256"),b=Buffer.alloc(8);
   let prev=-1;const few=[];
   const count=intervalCensus(45,k,result.caps,false,word=>{
     if(word<=prev)throw Error("unsorted catalogue");prev=word;b.writeBigUInt64LE(BigInt(word));hash.update(b);
     if(k>=23)few.push(word);
   });
   result.populations.push({...count,binary_sha256:hash.digest("hex"),...(k>=23?{catalogue:few}:{})});
 }
}else if(mode!=="caps")throw Error("usage: node interval-census.mjs caps|all OUTPUT.json");
writeFileSync(output,JSON.stringify(result)+"\n");
console.log(JSON.stringify({max45:result.caps[45],nodes:result.results.reduce((s,x)=>s+x.nodes,0),profiles:result.populations?.map(x=>x.solutions)}));