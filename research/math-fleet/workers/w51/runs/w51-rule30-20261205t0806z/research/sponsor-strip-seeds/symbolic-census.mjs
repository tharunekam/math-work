import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function symbolicCensus(r,n) {
  const width=Math.max(1,r+n),lanes=2**width,full=(1n<<BigInt(lanes))-1n;
  let row=Array.from({length:width},(_,i)=>{const stride=1n<<BigInt(i);return (full/((1n<<stride)+1n))<<stride});
  function next(cells,bit){
    const future=[];
    for(let i=0;i+1<cells.length;i++)future.push((i===0?(bit?full:0n):cells[i-1])^(cells[i]|cells[i+1]));
    return future;
  }
  for(let i=0;i<r;i++)row=next(row,1);
  const count=Array(n+1).fill(0),accepted=[];
  function visit(cells,prefix){
    count[prefix.length]++;
    if(prefix.length===n){accepted.push(prefix);return}
    for(let b=0;b<=1;b++){
      if(b===0&&cells[0]!==0n&&cells[0]!==full)continue;
      visit(next(cells,b),prefix+b);
    }
  }
  visit(row,"");
  return {r,n,width,lanes,count,accepted};
}

const sponsor=readFileSync(process.argv[2],"utf8");
if(createHash("sha256").update(sponsor).digest("hex")!=="5f753a65c66501999a4c9f2c330a593aa135735b9fd022462ea99d4fc5ccad2c")throw Error("unexpected sponsor source");
const steps=[0,1].map(bit=>JSON.parse(sponsor.match(new RegExp("def minDfa35Next"+bit+" : List Nat := (\\[[^\\]]+\\])"))[1]));
const result=symbolicCensus(9,12);
const added=result.accepted.filter(word=>{let q=0;for(const bit of word){q=steps[+bit][q];if(q===35)return true}return false});
console.log(JSON.stringify({horizon:result.width,seeds:result.lanes,counts:result.count,added},null,2));
