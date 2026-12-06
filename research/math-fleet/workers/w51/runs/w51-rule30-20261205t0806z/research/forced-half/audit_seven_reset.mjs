function auditCascade(){
  const advance=(state,y)=>{const c=state&1,l=state>>1;return (c<<1)|(y^(c|l));};
  const program=(s,w)=>{const q=[];for(const b of w){const y=b^((s&1)|(s>>1));q.push(y);s=advance(s,y);}q.push(0);return q;};
  const block=[..."01010100000001001100010101"].map(Number);
  const wire=w=>w.length?program(2,w.slice(1)):[];
  const words=[[]];for(let k=1;k<=14;k++){
    if(k%7)words.push([0,1,0,1,...wire(words.at(-1))]);
    else{let w=words[k-7];for(let j=0;j<7;j++)w=wire(w);words.push([...block,...w]);}
  }
  const step=(s,k,y)=>{let q=0;for(let i=0;i<k;i++){const b=(s>>>(2*i))&3;q|=advance(b,y)<<(2*i);y=b&1;}return q;};
  const drive=(s,k,w)=>{for(const y of w)s=step(s,k,y);return s;};
  const data=[];let tested=0;for(let k=1;k<=9;k++){const bound=4**k,w=words[k],target=drive(0,k,w);if(w.length!==4*k-2*Math.floor(k/7))throw Error("length");
    for(let i=0;i<bound;i++){if(drive(i,k,w)!==target)throw Error("reset state");tested++;}
    data.push({k,length:w.length,states:bound,terminal:target,word:w.join("")});}
  let x=834023;const next=()=>{x=(Math.imul(x,1664525)+1013904223)>>>0;return x;};
  for(let k=10;k<=14;k++){const w=words[k],target=drive(0,k,w);for(let a=0;a<4096;a++){if(drive(next()%(4**k),k,w)!==target)throw Error("sample reset");tested++;}}
  let physical=0;
  for(let k=1;k<=8;k++)for(let m=0;m<256;m++){
    const H=42,history=[BigInt(next())],wall=[];
    for(let t=0;t<k;t++){const b=next()&1;wall.push(b);const y=history.at(-1);history.push((y>>1n)^(y|(2n*y+BigInt(b))));}
    const tower=j=>{let state=0;for(let h=0;h<k;h++){const t=k-1-h,y=history[t],l=j?Number(y>>BigInt(j-1)&1n):wall[t],b=Number(y>>BigInt(j)&1n);state|=((l<<1)|b)<<(2*h);}return state;};
    let p=tower(0);for(let j=0;j<H;j++){p=step(p,k,Number(history[k]>>BigInt(j)&1n));if(p!==tower(j+1))throw Error("physical mismatch");physical++;}}
  let gate=0;for(let i=0;i<7;i++)gate|=2<<(2*i);
  if(drive(0,7,block)!==gate)throw Error("end gate");
  let st=gate,head="";for(let i=0;i<7;i++){head+=(st>>>12)&1;st=step(st,7,0)}
  if(head!==block.slice(0,7).join(""))throw Error("unavoidable prefix");
  return {seven_stage_word:block.join(''),known_stack:gate,first_unavoidable_lower_bits:head,all_initial_states_through:9,checks:tested,independent_physical_column_checks:physical,small:data};
}
console.log(JSON.stringify(auditCascade(),null,2));
