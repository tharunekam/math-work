import {readFile} from "node:fs/promises";

function traceAudit(delay){
 const count=new Uint32Array(1000),byWidth=new Uint32Array(30),D=new Uint8Array(262144),small=new Uint8Array(2048);let leaves=0,max=0,maxWord,tuple,high=17,witness=null,pairs=0;
 function reset(x,d){for(let j=0;j<d;j++)x=(((x<<1)|1)^(x|(x>>>1)))>>>0;return x>>>2;}
 for(let w=0;w<262144;w++){const a=delay[w%128];D[w]=10*a+delay[reset(w,a)%128];}
 let two=null;for(let bit=17;bit>=0&&!two;bit--){const m=2**bit;for(let w=0;w<262144;w++)if(!(w&m)&&D[w]!==D[w+m]){two={bit,first:w,second:w+m,traces:[D[w],D[w+m]]};break;}}
 for(let p=0;p<128;p++){const a=delay[p],beg=9+a,stride=2**beg;for(let t=0;t<2**(a+2);t++){
  const w=p+128*t,b=delay[reset(w,a)%128],size=2**(b+2),width=beg+b+2,mult=2**(29-width);
  for(let h=0;h<size;h++){const x=w+h*stride,f=reset(x,a),c=delay[reset(f,b)%128];small[h]=c;
   count[100*a+10*b+c]+=mult;byWidth[width]++;leaves++;
   if(a+b+c>max){max=a+b+c;maxWord=x;tuple=[a,b,c];}
  }
  for(let j=width-1;j>=Math.max(high+1,beg);j--){const m=2**(j-beg);let found=false;
    for(let h=0;h<size;h++)if(!(h&m)){pairs++;if(small[h]!==small[h+m]){const x=w+h*stride;high=j;witness={bit:j,first:x,second:x+2**j,traces:[[a,b,small[h]],[a,b,small[h+m]]]};found=true;break;}}
    if(found)break;
  }
 }}
 if(!two||!witness)throw Error("missing sharpness witness in the high-bit search");
 const rows=[...count.entries()].filter(x=>x[1]),total=rows.reduce((n,[k,v])=>n+v,0);
 if(total!==2**29||leaves!==24804736||rows.length!==463)throw Error("trace audit mismatch");
 return{complete_initial_window:29,tested_words:total,adaptive_leaves:leaves,realizable_triples:rows.length,max_three_waits:max,maximizer:maxWord,maximum_trace:tuple,exact_width_for_two:two.bit+1,two_witness:two,exact_width_for_three:high+1,three_witness:witness,upper_bit_comparisons:pairs,weighted_trace_histogram:rows,stop_width_histogram:[...byWidth.entries()].filter(x=>x[1])};
}

const path=process.argv[2];if(!path)throw Error("Supply W51BlackPairDelay.lean");
const raw=await readFile(path,"utf8"),t=BigInt(raw.match(/private def table : Nat := (\d+)/)[1]);
const d=Array.from({length:128},(_,i)=>Number((t>>BigInt(4*i))&15n));
console.log(JSON.stringify(traceAudit(d),null,2));
