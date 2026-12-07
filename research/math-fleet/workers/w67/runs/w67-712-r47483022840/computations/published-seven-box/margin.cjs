'use strict';
const {choose,range,pos,bits}=require('./box.cjs');
function partitions(){
  const v=range(7),out=[];
  for(const A of choose(v,3)){
    const rem=v.filter(x=>!A.includes(x));
    for(const B of choose(rem,2)){const C=rem.filter(x=>!B.includes(x));if(B[0]>C[0])continue;
      let mask=0n;for(const a of A)for(const b of B)for(const c of C)mask|=1n<<BigInt(pos(7,[a,b,c]));
      out.push(mask);
    }
  }
  if(new Set(out).size!==105)throw Error('partition set mismatch');
  return out;
}
function independentCensus(){
  const ids=range(35),base=1022376960,col=bits(base,7);
  const qs=choose(range(7),4).map(v=>choose(v,3).map(t=>pos(7,t)));
  const tests=ids.map(i=>qs.filter(q=>q.includes(i)).map(q=>q.filter(j=>i!==j)));
  const free=ids.filter(j=>!col[j]),masks=[];
  function dfs(i,m){
    if(i===free.length){masks.push(m);return}
    const t=free[i];dfs(i+1,m);
    if(tests[t].some(q=>q.every(j=>col[j])))return;
    col[t]=1;dfs(i+1,m+2**t);col[t]=0;
  }
  dfs(0,base);return masks.sort((a,b)=>a-b);
}
function gcd(x,y){while(y)[x,y]=[y,x%y];return x<0n?-x:x}
function fraction(x,y){const g=gcd(x,y);return [String(x/g),String(y/g)]}
function aggregate(cert,rows){
  const N=BigInt(cert.bound_numerator_unreduced),D=BigInt(cert.common_denominator_unreduced),P=partitions();
  let gap=null,ratio=null,maxBoxes=0,win=[],weighted=[],classes=new Map();
  for(const [mask,orbit,v] of rows){
    const m=BigInt(mask),z=BigInt(v),g=N-z,b=P.filter(p=>(p&m)===p).length;
    if(b===0||g<0n)throw Error('invalid box numerator');
    if(gap===null||g<gap){gap=g;win=[mask]}else if(g===gap)win.push(mask);
    if(ratio===null||g*ratio[1]<ratio[0]*BigInt(b)){ratio=[g,BigInt(b)];weighted=[mask]}
    else if(g*ratio[1]===ratio[0]*BigInt(b))weighted.push(mask);
    maxBoxes=Math.max(maxBoxes,b);
    const cl=classes.get(b)||{marked_types:0,marked_labelled:0,largest_column:null};
    cl.marked_types++;cl.marked_labelled+=orbit;
    if(cl.largest_column===null||z>BigInt(cl.largest_column))cl.largest_column=String(z);
    classes.set(b,cl);
  }
  const [gn,gd]=ratio,a=105n*gn,den=gd*D,subN=a*5n**12n,subD=den*9n**12n;
  const Q=10n**32n;
  const f=v=>D*(den*v*Q**11n+a*v**12n)-N*den*Q**12n;
  let lo=0n,hi=Q;
  while(hi-lo>1n){const mid=(lo+hi)/2n;if(f(mid)>=0n)hi=mid;else lo=mid}
  if(!(f(lo)<0n&&f(hi)>0n))throw Error('failed to isolate root');
  return {marked_types:rows.length,maximum_box_column:String(N-gap),minimum_gap:String(gap),minimum_gap_witnesses:win,maximum_boxes:maxBoxes,
    multiplicity_minimizers:weighted,box_coefficient:fraction(a,den),explicit_gain_at_five_ninths:fraction(subN,subD),
    unconditional_upper_bound:fraction(N*subD-D*subN,D*subD),algebraic_root:{lower:String(lo),upper:String(hi),denominator:String(Q)},
    by_box_count:Object.fromEntries([...classes.entries()].sort((a,b)=>a[0]-b[0]))};
}
module.exports={partitions,independentCensus,aggregate};
