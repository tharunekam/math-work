import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";

// The front starts one cell for each bit of the arbitrary finite western suffix.
// Widths were chosen by the independent lane-by-lane search. The checks below
// recompute the entire ordinary rolling state orbit at each chosen width.
const WIDTHS=[25,8,34,10,12,20,8,8,20,18,32,44,44,26,34,18,18,38];
const ETHER=[64,97,50,95];
function compress(delays) {
  const leaves=[];
  function descend(r,m){
    const h=delays[r];
    let constant=true;
    for(let q=r+m;q<delays.length;q+=m)if(delays[q]!==h){constant=false;break;}
    if(constant)leaves.push([r,m,h]);
    else {descend(r,2*m);descend(r+m,2*m);}
  }
  descend(0,1);
  return leaves;
}
function fullCycle(offset,width){
  const highMask=width>=32?2**(width-32)-1:0,lowMask=width>=32?-1:2**width-1;
  const seed=1<<offset, delays=[];
  let lo=seed,hi=0,steps=0;
  for(;;){
    const t=steps;
    if(t%7===0){
      let l=lo,h=hi,delta=-1;
      for(let j=0;j<width;j++){
        const wall=(t+j)&1;
        if(wall && !(l&1)){delta=j;break;}
        const nextLow=((l>>>1)|(h<<31))^(l|(l<<1)|wall);
        const nextHigh=(h>>>1)^(h|(h<<1)|(l>>>31));
        l=nextLow&lowMask;h=nextHigh&highMask;
      }
      if(delta<0)throw Error("An unclassified arrival q="+(t/7)+" at offset "+offset);
      delays.push(delta);
    }
    const x=(ETHER[t%4]>>(t%7))&1,y=(ETHER[t%4]>>((t+1)%7))&1;
    const nextHi=(hi^((hi<<1)|(lo>>>31)|(hi<<2)|(lo>>>30)))&highMask;
    lo=(lo^((lo<<1)|x|(lo<<2)|(x<<1)|y))&lowMask;hi=nextHi;steps++;
    if(steps%28===0&&lo===seed&&hi===0)break;
    if(steps>15000000)throw Error("No complete aligned return within the registered cap");
  }
  const xs=Uint8Array.from(delays), leaves=compress(xs);
  let max=0;for(const h of xs)max=Math.max(max,h);
  return {offset,width,cycle_ticks:steps,checked_residues:xs.length,maximum_delay:max,
    digest:createHash("sha256").update(xs).digest("hex"),classes:leaves};
}

// This independent computation works one spatial lane at a time. Each lane is
// the time-prefix XOR of the OR of the two preceding lanes. The physical seed
// supplies its initial integration constant. A full previous period either
// restores the bit or complements it, in which case the period doubles.
function lifted(offset,maxWidth){
  const gates=k=>{
    const ar=new Uint32Array(7);
    for(let t=0;t<224;t++)if((ETHER[t%4]>>((t+k)%7))&1)ar[t>>>5]|=1<<(t&31);
    return {ar,flip:false};
  };
  const word=(v,i)=>v.ar[i%v.ar.length]^(v.flip&&Math.floor(i/v.ar.length)%2?-1:0);
  let a=gates(0),b=gates(1),P=224;
  let pending=Array.from({length:32},(_,r)=>({r,s:0n}));
  const leaves=[];
  for(let j=0;j<maxWidth&&pending.length;j++){
    const n=P/32,ar=new Uint32Array(n),start=Number(j===offset);
    let carry=start;
    for(let i=0;i<n;i++){
      let v=word(a,i)|word(b,i);
      v^=v<<1;v^=v<<2;v^=v<<4;v^=v<<8;v^=v<<16;
      ar[i]=(v<<1)^(carry?-1:0);carry^=v>>>31;
    }
    const flip=Boolean(carry^start),next={ar,flip};
    if(flip){pending=pending.concat(pending.map(z=>({...z,r:z.r+P/7})));P*=2;}
    const todo=[];
    for(const old of pending){
      const t=7*old.r,at=(word(next,Math.floor(t/32))>>>(t%32))&1;
      const s=old.s|(BigInt(at)<<BigInt(j));
      let z=s;
      for(let k=0;k<j;k++)z=(z>>1n)^(z|(z<<1n)|BigInt((t+k)%2));
      if((t+j)%2===1 && !(z&1n))leaves.push([old.r,P/7,j]);
      else todo.push({r:old.r,s});
    }
    pending=todo;b=a;a=next;
  }
  if(pending.length)throw Error("Independent prefix computation has unresolved classes");
  return {period:P/7,leaves};
}
export function audit(){
  const result=[];
  for(const [i,width] of WIDTHS.entries()){
    const primary=fullCycle(i,width), second=lifted(i,width);
    const common=Math.max(primary.checked_residues,second.period);
    const expand=(leaves)=>{
      const vals=new Int16Array(common).fill(-1);
      for(const [r,m,h] of leaves)for(let q=r;q<common;q+=m){
        if(vals[q]!==-1)throw Error("Residue classes overlap");vals[q]=h;
      }
      return vals;
    };
    const x=expand(primary.classes),y=expand(second.leaves);
    for(let q=0;q<common;q++)if(x[q]<0||x[q]!==y[q])throw Error("Two independent front computations disagree");
    primary.independent_residues=common;result.push(primary);
  }
  return {offsets:result,maximal_uniform_delay:Math.max(...result.map(r=>r.maximum_delay)),
    ordinary_ticks_checked:result.reduce((a,r)=>a+r.cycle_ticks,0),
    ordinary_cut_residues_checked:result.reduce((a,r)=>a+r.checked_residues,0),
    independently_compared_residues:result.reduce((a,r)=>a+r.independent_residues,0)};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const out=JSON.stringify(audit(),null,2)+"\n";
  if(process.argv[2]){if(readFileSync(process.argv[2],"utf8").replaceAll("\r\n","\n")!==out)throw Error("Receipt differs");}
  else process.stdout.write(out);
}
