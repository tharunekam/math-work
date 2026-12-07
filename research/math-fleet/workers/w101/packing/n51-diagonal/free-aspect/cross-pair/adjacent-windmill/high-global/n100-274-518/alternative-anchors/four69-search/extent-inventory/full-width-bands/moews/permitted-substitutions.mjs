export function permittedExpansions(rules,allowed) {
 const memo=[],recipes=[],seen=new Map(),M=rules.reduce((n,row)=>Math.max(n,row[0]),100);
 const options=Array.from({length:M+1},()=>[]);for(const [k,h]of rules)options[k].push(h);
 const bits=m=>{const out=[];let k=1;while(m){if(m&1n)out.push(k);k++;m>>=1n;}return out;};
 function combine(labels){
  const ord=labels.slice().sort((a,b)=>(memo[a]?.length??0)-(memo[b]?.length??0));
  let states=new Map([[0n,[]]]);
  for(const k of ord){const next=new Map();for(const a of memo[k]??[])for(const [b,trace]of states)if(!(a&b))next.set(a|b,trace.concat([[k,a.toString(16)]]));states=next;if(!states.size)break;}return states;
 }
 for(let k=1;k<=M;k++){
  const record=new Map(),bit=1n<<BigInt(k-1);if(bit&allowed)record.set(bit,null);
  for(const h of options[k]){const mask=BigInt("0x"+h),labels=bits(mask);if(labels.at(-1)>=k)throw Error("nondecreasing cut");
   for(const [m,children]of combine(labels))if(!record.has(m))record.set(m,{rule:h,children});
  }
  memo[k]=[...record.keys()];recipes[k]=[...record].map(([m,v])=>[m.toString(16),v]);
 }
 return{memo,recipes,combine};
}