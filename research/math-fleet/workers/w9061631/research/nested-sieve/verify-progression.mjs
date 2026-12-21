import {writeFileSync} from "node:fs";
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
const C=278460;
let totalIndices=0,compatibleDivisors=0,noncoprime=0,zeroBlocks=0;
const examples=[];
for(let T=1;T<=500;T++){
  const m=5*T-1,g=gcd(C,m),N=m/g,allowed=[];
  for(let v=1;v<=T;v++) if(T%v===0&&(1+5*v)%g===0) allowed.push(v);
  const actual=new Map();
  for(let k=0;k<N;k++){
    for(let v=1;v<=T;v++) if(T%v===0&&(C*k+1+5*v)%m===0) {
      if(actual.has(k)) throw Error("distinct divisors collide at "+m);
      actual.set(k,v);
    }
  }
  if(actual.size!==allowed.length||allowed.some(v=>!Array.from(actual.values()).includes(v))) throw Error("progression mismatch");
  totalIndices+=N;compatibleDivisors+=allowed.length;if(g>1)noncoprime++;if(!allowed.length)zeroBlocks++;
  if([1,2,4,5,7,12,30,36,60,96,120,180,256,420].includes(T))examples.push({T,m,g,period:N,excluded:allowed.length,divisors:allowed});
}
const receipt={C,limit:500,totalIndices,compatibleDivisors,noncoprime,zeroBlocks,examples};
writeFileSync(process.argv[2],JSON.stringify(receipt,null,2)+"\n");
