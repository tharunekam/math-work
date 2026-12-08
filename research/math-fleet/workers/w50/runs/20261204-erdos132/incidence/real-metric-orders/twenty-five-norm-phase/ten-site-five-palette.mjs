// Independent exact check of the order-ten, five-colour entries used by the diameter budget.
// Usage: node ten-site-five-palette.mjs /path/to/seven-distances/data
// Source: alonamit1729/planar-distance-sets@f60293a1805d5574a842e128c09d9d1d884dc78c.
import {readFileSync} from "node:fs";
import {join} from "node:path";
const directory=process.argv[2],read=name=>JSON.parse(readFileSync(join(directory,name),"utf8"));
const {n,count,patterns}=read("L10.json"),solutions=read("solutions.json");
if(n!==10 || count!==228 || patterns.length!==count || solutions.length!==count)throw Error("wrong catalogue");
const rational=[],other=[];
for(let i=0;i<count;i++){
 const word=patterns[i];if(Math.max(...word)!==4)continue;
 if(word.length!==45 || solutions[i].length!==1)throw Error("wrong five-hue input");
 const masses=[0,1,2,3,4].map(c=>word.filter(x=>x===c).length);
 const s=solutions[i][0];
 if(s.f===null){
  const fractions=s.lengths.map(st=>{const [n,d="1"]=st.split("/");return[BigInt(n),BigInt(d)];});
  fractions.sort(([p,q],[r,s])=>p*s<r*q?-1:p*s>r*q?1:0);
  const [u,v]=fractions[0],want=[1n,3n,4n,7n,9n];
  if(fractions.length!==5 || fractions.some(([p,q],j)=>p*v!==want[j]*u*q))throw Error("different rational spectrum");
  rational.push(i);
 }else{
  const least=Math.min(...masses);
  if(least<5)throw Error("a non-rational entry can have sparse diameter");
  other.push({i,least});
 }
}
if(rational.length!==15 || other.length!==4)throw Error("incomplete enumeration");
console.log(JSON.stringify({rational,other},null,2));
