// Run with Node.js. Checks the exact residue tables and the directed graph.
function verifyModTenGraph(){
  const digits=Array.from({length:10},(_,i)=>i);
  const residue=(n)=>(n%10+10)%10;
  const C2=new Set, C5=new Set;
  // 9 = S f² modulo 10, and d, S and f are all coprime to ten.
  const Sallowed=digits.filter(S=>digits.some(f=>residue(S*f*f)===9));
  for(const S of Sallowed)for(const a of digits){C2.add(residue(2*S*a*a));C5.add(residue(5*S*a*a))}
  const sorted=set=>[...set].sort((a,b)=>a-b);
  if(String(Sallowed)!=="1,9"||String(sorted(C2))!=="0,2,8"||String(sorted(C5))!=="0,5")throw Error("residue class mismatch");
  const possible=(x,y)=>(C5.has(x)&&C2.has(y))||(C2.has(x)&&C5.has(y));
  const edges=digits.map(b=>digits.filter(a=>{
    const jump=Math.abs(b-a);
    if(b!==0&&possible(a,jump))return false;
    for(const c of digits){
      const x=residue(a-c),y=residue(jump-Math.abs(b-c));
      if(c!==a&&possible(x,y))return false;
    }
    return true;
  }));
  const allAlphabets=[];
  for(let mask=1;mask<1<<10;mask++){
    const ds=digits.filter(x=>mask>>x&1);
    if(ds.every(x=>ds.every(y=>edges[x].includes(y))))allAlphabets.push(ds);
  }
  const maximal=allAlphabets.filter(a=>!allAlphabets.some(b=>a.length<b.length&&a.every(x=>b.includes(x))));
  if(!maximal.some(ds=>String(ds)==="0,3,6,9"))throw Error("missing ternary digit multiples");
  const traces=[];
  let A=digits.map(i=>digits.map(j=>BigInt(i===j)));
  for(let w=1;w<=24;w++){
    A=A.map(row=>digits.map(j=>edges.reduce((s,out,i)=>s+(out.includes(j)?row[i]:0n),0n)));
    const n=digits.reduce((s,i)=>s+A[i][i],0n);
    if(w<=5){
      let count=0n;
      for(let m=0;m<10**w;m++){
        const word=Array.from({length:w},(_,j)=>Math.floor(m/10**j)%10);
        if(word.every((x,i)=>edges[x].includes(word[(i+1)%w])))count++;
      }
      if(n!==count)throw Error("word count mismatch");
    }
    traces.push(String(n));
  }
  return {squarefreeResidues:Sallowed,lastDigits2S:sorted(C2),lastDigits5S:sorted(C5),edges,maximalCompleteAlphabets:maximal,pointedWordsByWidth:traces};
}
console.log(JSON.stringify(verifyModTenGraph(),null,2));
