/** Verify every hint and witness, then replay all six ranks with the selected physical layouts. */
import {readFileSync} from "node:fs";
import {generateRank} from "../reproduce.mjs";
import {incremental} from "./incremental.mjs";
const source=readFileSync(process.argv[2],"utf8");
function table(name,size){
 const start=source.indexOf("private def "+name+" : Array Nat := #[");
 if(start<0)throw Error(name);
 const rows=source.slice(start,source.indexOf("]",start)).match(/0x[0-9a-f]+/g).map(BigInt);
 if(rows.length!==size)throw Error("Wrong policy rows for "+name);
 return rows;
}
const bottom=table("bottom",1688),middle=table("middle",798),top=table("top",256);
function hint(w,family){
 const upper=Number((top[family*128+(w>>>16)]>>BigInt(10*((w>>>10)&63)))&1023n);
 const lower=Number((middle[upper]>>BigInt(11*((w>>>5)&31)))&2047n);
 return Number((bottom[lower]>>BigInt(7*(w&31)))&127n);
}
function capacity(){
 const bank=new Uint8Array(4096);
 for(let x=1;x<4096;x++){let f=true;for(let d=1;d<4;d++)if(x&(x>>>d)&(x>>>(2*d))&(x>>>(3*d)))f=false;if(f)bank[x]=1+bank[x&(x-1)];}
 for(let p=1;p<4096;p*=2)for(let w=0;w<4096;w++)if(w&p)bank[w]=Math.max(bank[w],bank[w^p]);
 return bank;
}
const layouts=[[[11,11],[12,10],[10,12],[5,12,5]],[[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7]]];
function selected(bank,board,width,id){let total=0;for(const n of layouts[width-22][id]){total+=bank[board&((1<<n)-1)];board>>>=n;}return Math.min(width-9,total);}
const bank=capacity();
for(let width=22;width<=23;width++){
 for(let w=0;w<2**width;w++){
  const h=hint(w,width-22),actual=selected(bank,w,width,h&7);
  let best=width-9;
  for(let j=0;j<layouts[width-22].length;j++)best=Math.min(best,selected(bank,w,width,j));
  if(actual!==best || (h>>>3)!==best)throw Error("Incorrect layout or value at "+width+","+w);
 }
}
let hintCalls=0,capacityCalls=0,attempts=0;
function packs(near,far,bank){
 const a=hint(near,0),b=hint(far,1);
 hintCalls+=2;
 if((a>>>3)+(b>>>3)>18)return false;
 attempts++;
 capacityCalls+=layouts[0][a&7].length+layouts[1][b&7].length;
 return selected(bank,near,22,a&7)+selected(bank,far,23,b&7)<=18;
}
const expected=[1680655,4957051,5212424,2417915,448867,7251],ranks=[];
for(let k=14;k>=9;k--){
 const words=[];generateRank(k,words);
 const begin=Date.now(),right=incremental(words,12,packs);
 if(right.fails||right.nodes!==expected[k-9])throw Error("Wrong physical coverage at "+k);
 ranks.push({tail_population:k,...right,ms:Date.now()-begin});
}
console.log(JSON.stringify({checked_masks:2**22+2**23,hint_calls:hintCalls,leaf_attempts:attempts,capacity_calls:capacityCalls,ranks},null,2));
