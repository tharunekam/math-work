// Extract sufficient positive prefix conditions from independently generated physical certificates.
import {gunzipSync} from "node:zlib";
import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
function deriveCores(lines){
 const half=(1n<<45n)-1n,rows=[],bits=Array.from({length:45},(_,i)=>1n<<BigInt(i));
 const card=m=>{let n=0;while(m){m&=m-1n;n++;}return n;};
 for(const [width,cap] of [[4,3],[12,8],[18,11],[24,14]])
  for(let step=1;(width-1)*step<90;step++)
   for(let start=0;start+(width-1)*step<90;start++){
    let m=0n;for(let j=0;j<width;j++)m|=1n<<BigInt(start+j*step);
    const right=m>>45n;if(right)rows.push({left:m&half,right,cap});
   }
 let totalNodes=0,totalLeaves=0;
 const profiles=lines.map(p=>BigInt(p[0])),certificates=[];
 for(const [index,[num,root]] of lines.entries()){
   const m=BigInt(num),positions=bits.filter(b=>b&m),constraints=[];
   if(positions.length!==21)throw Error("source population");
   function walk(t,yes,no){
     totalNodes++;
     if(t[0]==="s"){
       const b=bits[t[1]];if(!b||(b&(yes|no)))throw Error("multiple decision");
       walk(t[2],yes|b,no);walk(t[3],yes,no|b);return;
     }
     totalLeaves++;
     const [tag,den,ids]=t;if(tag!=="l"||!(den===0||den===1))throw Error("tag");
     let union=0n,allow=0;const wt=new Uint8Array(21);
     for(const id of ids){
       const r=rows[id];if(!r)throw Error("physical index");
       allow+=r.cap-card(yes&r.right);union|=r.right;
       positions.forEach((b,k)=>{if(b&r.left)wt[k]++;});
     }
     const requirement=den===0?allow+1:allow+card(yes)+card(half&~(yes|no|union))-19;
     if(den===0&&ids.length!==1)throw Error("bad conflict");
     const spare=wt.reduce((a,b)=>a+b,0)-requirement;
     if(spare<0)throw Error("invalid initial certificate");if(requirement>0)constraints.push({wt,spare});
   }
   walk(root,0n,0n);
   const order=positions.map((_,i)=>i),choices=[];
   for(const ordering of [order,order.slice().reverse()]){
     let a=m;const spare=constraints.map(v=>v.spare);
     for(const k of ordering){
       if(constraints.some((v,j)=>v.wt[k]>spare[j]))continue;
       a^=positions[k];constraints.forEach((v,j)=>spare[j]-=v.wt[k]);
     }
     for(const q of constraints){
       const lost=positions.reduce((s,b,j)=>s+((b&a)?0:q.wt[j]),0);
       if(lost>q.spare)throw Error("lost required positive site");
     }
     choices.push(a);
   }
   choices.sort((a,b)=>card(a)-card(b)||(a<b?-1:a>b?1:0));
   const a=choices[0];certificates.push({index,prefix:num,anchor:Number(a),size:card(a),sample:profiles.filter(q=>(q&a)===a).length});
 }
 const sizes={},cover=certificates.reduce((s,q)=>(sizes[q.size]=(sizes[q.size]||0)+1,s+q.sample),0);
 return {profiles:lines.length,distinct:new Set(certificates.map(q=>q.anchor)).size,nodes:totalNodes,leaves:totalLeaves,anchor_sizes:sizes,sample_certified_incidences:cover,certificates};
}
const source=new URL("../erasures/spread21/physical-trees.jsonl.gz",import.meta.url);
const receipt=JSON.parse(readFileSync(new URL("../erasures/spread21/receipt.json",import.meta.url)));
const raw=gunzipSync(readFileSync(source));if(createHash("sha256").update(raw).digest("hex")!==receipt.trace_sha256)throw Error("source hash");
const result=deriveCores(raw.toString().trim().split("\n").map(JSON.parse));
writeFileSync(process.argv[2],JSON.stringify(result)+"\n");
console.log(JSON.stringify({...result,certificates:undefined}));