/** Compile and audit the exact minimal positive family. Terminal IDs 0 and 1 denote false and true. */
export function compileExact(positive) {
  let current=new Uint32Array(1<<22);
  for(const [mask] of positive){if(current[mask])throw Error('duplicate positive');current[mask]=1;}
  const encoded=[],widths=[];
  for(let k=0;k<22;k++){
    const unique=new Map(),next=new Uint32Array(current.length/2);
    for(let i=0;i<next.length;i++){
      const a=current[2*i],b=current[2*i+1];
      if(a===b){next[i]=a;continue;}
      if(Math.max(a,b)>=32768)throw Error('node index overflow');
      const key=a*32768+b;
      if(!unique.has(key)){unique.set(key,encoded.length+2);encoded.push(key*32+k);}
      next[i]=unique.get(key);
    }
    widths.push(unique.size);current=next;
  }
  return {encoded,widths,root:current[0]};
}

export function exactMember(table,word) {
  if(!Number.isInteger(word)||word<0||word>=1<<22)return false;
  let id=table.root,last=22;
  while(id>1){
    const row=table.encoded[id-2],k=row%32,children=Math.floor(row/32);
    if(k>=last)throw Error('unordered diagram');
    id=(word&(2**k))?children%32768:Math.floor(children/32768);
    last=k;
  }
  return id===1;
}
