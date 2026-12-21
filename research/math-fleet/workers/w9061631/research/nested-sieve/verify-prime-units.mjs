import {writeFileSync} from "node:fs";
function gcd(a,b) { while (b) [a,b] = [b,a%b]; return a; }
let positions=0, reduced=0, excluded=0;
const extreme=[];
for(let T=1;T<=500;T++){
  const m=5*T-1;
  const vs=Array.from({length:T},(_,j)=>j+1).filter(v=>T%v===0);
  const blocked=new Set(vs.map(v=>(m-5*v%m)%m));
  const units=Array.from({length:m},(_,i)=>i).filter(i=>gcd(i,m)===1);
  const allowed=units.filter(i=>!blocked.has(i));
  if(allowed.length+vs.length!==units.length || Array.from(blocked).some(v=>gcd(v,m)!==1)) throw Error("wrong unit count for "+m);
  positions+=m;reduced+=units.length;excluded+=blocked.size;
  if(T<=5 || [7,12,36,60,180,360,420].includes(T))extreme.push({T,m,totient:units.length,tau:vs.length,allowed:allowed.length});
}
const report={limit:500,positions,reduced,excluded,example:extreme};
writeFileSync(process.argv[2],JSON.stringify(report,null,2)+"\n");
