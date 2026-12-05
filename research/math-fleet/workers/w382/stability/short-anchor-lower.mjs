// Disprove a short positive anchor by branching independently on membership decisions.
import {readFileSync,writeFileSync} from "node:fs";
function excludeShortAnchor(W,limit,emit=()=>{}){
 const index=new Map(W.map((v,i)=>[v,i])),site=Array.from({length:90},(_,i)=>i);
 const outside=site.filter(v=>!index.has(v)),bits=W.map((_,i)=>1n<<BigInt(i));
 const options=outside.map(y=>{const blocks=[];
   for(let j=0;j<4;j++)for(let d=1;d<=29;d++){const a=y-j*d,b=[a,a+d,a+2*d,a+3*d];
     if(a<0||b[3]>=90)continue;
     const rest=b.filter(x=>x!==y);if(rest.every(x=>index.has(x)))blocks.push(rest.reduce((mask,x)=>mask|bits[index.get(x)],0n));}
   return blocks;});
 const card=x=>{let n=0;while(x){x&=x-1n;n++;}return n;};
 const stats={nodes:0,empty:0,size:0,packing:0,forced:0,split:0,max_depth:0};
 function go(selected,absent,depth){
   stats.nodes++;stats.max_depth=Math.max(stats.max_depth,depth);
   const c=card(selected);if(c>limit){stats.size++;emit([0]);return false;}
   const constraints=[],forceRows=[];let required=0n;
   for(const [fi,f] of options.entries()){
     if(f.some(v=>(v&selected)===v))continue;
     const possible=f.filter(v=>!(v&absent)).map(v=>v&~selected);
     if(!possible.length){stats.empty++;emit([1,outside[fi]]);return false;}
     let common=possible[0],union=0n,minimum=4;
     for(const v of possible){common&=v;union|=v;minimum=Math.min(minimum,card(v));}
     if(common&~required)forceRows.push(outside[fi]);required|=common;constraints.push({y:outside[fi],possible,union,minimum,span:card(union)});
   }
   if(!constraints.length)return selected;
   if(required){stats.forced++;emit([2,...forceRows]);return go(selected|required,absent,depth+1);}
   constraints.sort((a,b)=>b.minimum-a.minimum||a.span-b.span);
   let spent=0n,needed=0;const packing=[];
   for(const p of constraints)if(!(spent&p.union)){spent|=p.union;needed+=p.minimum;packing.push(p.y);}
   if(c+needed>limit){stats.packing++;emit([3,...packing]);return false;}
   const weight=new Float64Array(40);
   for(const f of constraints){const n=f.possible.length;for(const m of f.possible)for(let i=0;i<40;i++)if(m&bits[i])weight[i]+=1/(n*n);}
   let j=-1;for(let i=0;i<40;i++)if(weight[i]>0&&(j<0||weight[i]>weight[j]))j=i;
   if(j<0)throw Error("empty split");
   stats.split++;emit([4,W[j]]);const left=go(selected,absent|bits[j],depth+1);if(left!==false)return left;
   return go(selected|bits[j],absent,depth+1);
 }
 const result=go(0n,0n,0);
 if(result!==false&&(!options.every(f=>f.some(v=>(v&result)===v))||card(result)>limit))throw Error("invalid anchor");
 return {limit,anchor:result===false?null:W.filter((_,i)=>!!(result&bits[i])),stats};
}
const data=JSON.parse(readFileSync(new URL("./complement-33.json",import.meta.url)));
const tape=[];
const result=excludeShortAnchor(data.witness,Number(process.argv[2]),r=>tape.push(r));
if(process.argv[4]&&result.anchor===null)writeFileSync(process.argv[4],JSON.stringify(tape)+"\n");
writeFileSync(process.argv[3],JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify(result));