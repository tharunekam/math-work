function widthAudit(){
 const assert=(b,s)=>{if(!b)throw Error(s)}, maxK=9;
 function machine(k){const n=2**k,flags=Array.from({length:n},(_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(n))-1n,even=flags.reduce((a,s,i)=>i%2?a:a|s,0n);
  function scalar(s,b,z){let t=0;for(let i=0;i<k;i++){const left=i?s>>(i-1)&1:b,here=s>>i&1,right=i+1===k?z:s>>(i+1)&1;t|=(left^(here|right))<<i}return t}
  let succ=[0,1].map(b=>Array.from({length:n},(_,s)=>flags[scalar(s,b,0)]|flags[scalar(s,b,1)]));
  const memo=[new Map(),new Map()];function image(s,b){if(!memo[b].has(s)){let t=0n;for(let i=0;i<n;i++)if(s&flags[i])t|=succ[b][i];memo[b].set(s,t)}return memo[b].get(s)}
  function next(s,b){if(!s||(!b&&(s&even)&&(s&(full^even))))return 0n;return image(s,b)}
  let shields=[full];for(let r=1;r<=9;r++)shields.push(image(shields.at(-1),1));return{n,full,image,next,scalar,shields}
 }
 const all=[null];for(let k=1;k<=maxK;k++)all.push(machine(k));let transitions=0,packed=0,comparison=0,stable=0;
 for(let l=1;l<=maxK;l++)for(let s=0;s<all[l].n;s++)for(let b=0;b<=1;b++)for(let z=0;z<=1;z++){const t=all[l].scalar(s,b,z),compact=(((s<<1)|b)^(s|(s>>1)|(z<<(l-1))))&((1<<l)-1);assert(t===compact,"encoded local rule");packed++;
 for(let k=1;k<l;k++){const mask=(1<<k)-1;assert((t&mask)===all[k].scalar(s&mask,b,(s>>k)&1),"persistent strip projection");transitions++}}
 for(let r=0;r<=9;r++){const initial=all.slice(1).map(m=>m.shields[r]);let current=[initial];for(let n=0;n<=8;n++){let following=[];for(const st of current){for(let k=1;k<=maxK;k++)for(let l=k+1;l<=maxK;l++){comparison++;if(st[k-1]!==0n)assert(st[l-1]!==0n,"tail width monotonicity");if(r+n<=k){stable++;assert((st[k-1]===0n)===(st[l-1]===0n),"horizon bound")}}if(n<8)for(let b=0;b<2;b++)following.push(st.map((v,i)=>all[i+1].next(v,b)))}current=following}}
 const witness=[];for(const[k,word]of [[4,"0"],[5,"0000000000100"],[6,"010011111110"],[7,"1111110111101111101110"],[8,"0000000110111111101110"]]){const verdict=[];for(let j of[k,k+1]){let s=all[j].shields[9],fail=null;for(let i=0;i<word.length;i++){s=all[j].next(s,+word[i]);if(s===0n){fail=i;break}}verdict.push({width:j,final_mask:"0x"+s.toString(16),first_failure:fail})}assert(verdict[0].first_failure!==null&&verdict[1].first_failure===null,"strict witness");witness.push({from:k,to:k+1,word,verdict})}
 return{scalar_encoded_steps:packed,all_exterior_bit_projections:transitions,positive_width_comparisons:comparison,comparable_horizon_equalities:stable,exhaustive_widths:[1,maxK],exhaustive_shields:[0,9],exhaustive_tail_lengths:[0,8],strict_width_witnesses_after_nine_black:witness,formal_kernel_status:"PENDING"};
}

console.log(JSON.stringify(widthAudit(), null, 2));
