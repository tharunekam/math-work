export function partitionMiddle(source,endpoint,parts=4) {
  const capacityDefinition = `def levels : List (ℕ × ℕ × ℕ × ℕ) :=\n  [(14,4,2,15), (62,6,4,63), (254,8,5,255), (1022,10,7,1023), (4094,12,9,4095),\n   (16382,14,11,16383), (16384,16,10,65535), (32768,16,11,65535),\n   (65534,16,12,65535), (65536,17,12,131071), (131072,18,13,262143),\n   (262144,19,14,524287), (524286,19,15,524287)]\n`;
  const capacityPattern = /def levels : List \(ℕ × ℕ × ℕ × ℕ\) :=[\s\S]*?(?=def ecntL)/;
  if (!capacityPattern.test(source)) throw Error('missing exact popcount capacity table');
  source = source.replace(capacityPattern, capacityDefinition);
  const pattern=/theorem m(\d+) : At (\d+) \((-?\d+)\) := midAdvance (\d+) (\d+) \((-?\d+)\) (\w+)/g;
  const rows=[...source.matchAll(pattern)].map(m=>({name:'m'+m[1],A:BigInt(m[2]),value:BigInt(m[3]),S:m[4],n:m[5],delta:BigInt(m[6]),previous:m[7]}));
  if(!rows.length)throw Error('no rows');
  let A=0n,v=0n;
  for (const row of rows){if(row.A!==A+BigInt(row.S)*BigInt(row.n)||row.value!==v+row.delta)throw Error('state mismatch');A=row.A;v=row.value;}
  const canonicalBase='OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H'+endpoint+'.R1.H3';
  const module='OMA.R_'+canonicalBase.replace(/[.-]/g,'_')+'_R1';
  const data='W844MiddlePartitions'+endpoint;
  const boundary=source.indexOf('theorem '+rows[0].name+' : At');
  if(boundary<0)throw Error('wrong first state');
  const firstSection=source.indexOf('section\n');
  const imports=source.slice(0,firstSection);
  const prefix=imports+'namespace '+data+'\n\n'+source.slice(firstSection,boundary)
    +'end W844Large'+endpoint+'\nend\n\nend '+data+'\n\n';
  const globals=source.match(/abbrev At \(A : ℕ\) \(v : ℤ\) := state (\d+) (\d+) (\d+) (\d+) A = v/);
  if(!globals)throw Error('globals');
  const [x,y,Re,s]=globals.slice(1);
  const state=a=>`${data}.H2MiddleChain.state ${x} ${y} ${Re} ${s} ${a}`;
  const blocks=[];
  let priorA=0n,priorV=0n;
  for(let j=0;j<parts;j++){
    const first=Math.floor(j*rows.length/parts),last=Math.floor((j+1)*rows.length/parts);
    const list=rows.slice(first,last),end=list.at(-1);
    blocks.push({rows:list,start:priorA,valueBefore:priorV,end:end.A,delta:end.value-priorV,endValue:end.value});
    priorA=end.A;priorV=end.value;
  }
  let reduction=prefix+'namespace '+module+'\n\n';
  blocks.forEach((b,i)=>{reduction+=`/-- Exact change of the middle special-leaf prefix sum from ${b.start} to ${b.end}. -/\ndef H${i+1} : Prop := ${state(b.end)} = ${state(b.start)} + (${b.delta} : ℤ)\n\n`;});
  reduction+='theorem main : '+blocks.map((_,i)=>'H'+(i+1)).join(' → ')+' → '+source.match(/theorem OMA\.solution : ([\w.]+) :=/)[1]+' := by\n';
  reduction+='  intro '+blocks.map((_,i)=>'h'+(i+1)).join(' ')+'\n';
  blocks.forEach((b,i)=>{reduction+=`  change ${state(b.end)} = ${state(b.start)} + (${b.delta} : ℤ) at h${i+1}\n`;});
  reduction+=`  have finalState : ${state(priorA)} = (${priorV} : ℤ) := by\n`;
  reduction+='    rw ['+blocks.map((_,i)=>'h'+(i+1)).reverse().join(', ')+', '+data+'.H2MiddleChain.start]\n    norm_num\n';
  const finish=source.slice(source.indexOf('theorem exactMiddle :'),source.indexOf('theorem middle :'));
  const d=finish.match(/\(d := (\d+)\)/)?.[1];
  if(!d)throw Error('missingdepth');
  reduction+=`  have complete := ${data}.H2MiddleChain.finish (x := ${x}) (y := ${y}) (Re := ${Re}) (s := ${s}) (d := ${d}) (A := ${priorA}) (M := 0)\n    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)\n`;
  reduction+=`  have exactMiddle : ${data}.H2Finish.mid ${x} ${y} ${Re} = (${priorV} : ℤ) :=\n    (Int.modEq_zero_iff.mp complete).trans finalState\n`;
  const residue=source.match(/theorem middle : H2Finish\.mid \d+ \d+ \d+ % (\d+) = (\d+) :=/);
  if(!residue)throw Error('residue');
  reduction+=`  change ${data}.H2Finish.mid ${x} ${y} ${Re} % ${residue[1]} = ${residue[2]}\n  rw [exactMiddle]\n  decide\n\nend ${module}\n`;
  const files={['reductions/'+canonicalBase+'.R1.lean']:reduction};
  blocks.forEach((b,index)=>{
    const ns='W844MiddlePart'+endpoint+'_'+(index+1);
    let proof=`import OMAReductions.${module.slice(4)}\n\n-- This certificate checks the corresponding interval of @tharunekam's exact sweep.\n-- Its common arithmetic and sieve lemmas credit @tushargupta-hy in the prerequisite reduction.\n\nnamespace ${ns}\n\nabbrev At (A : ℕ) (v : ℤ) : Prop := ${state('A')} = ${state(b.start)} + v\n\ntheorem initialState : At ${b.start} 0 := by simp [At]\n\n`;
    let previous='initialState';
    for(const r of b.rows){
      proof+=`theorem ${r.name} : At ${r.A} (${r.value-b.valueBefore}) :=\n  ${data}.W844Large${endpoint}.midAdvance ${r.S} ${r.n} (${r.delta}) ${previous} (hadd := by omega)\n`;
      previous=r.name;
    }
    proof+=`\nend ${ns}\n\ntheorem OMA.solution : ${module}.H${index+1} := by\n  exact ${ns}.${previous}\n`;
    files['proofs/'+canonicalBase+'.R1.H'+(index+1)+'.lean']=proof;
  });
  return {files,summary:blocks.map((b,i)=>({part:i+1,from:b.start.toString(),to:b.end.toString(),delta:b.delta.toString(),checkpoints:b.rows.length})),rows:rows.length};
}
