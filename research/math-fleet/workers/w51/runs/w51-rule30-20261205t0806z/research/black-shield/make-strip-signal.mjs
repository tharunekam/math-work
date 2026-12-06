export function makeSignalCase(trace) {
  const {width,initial,center,exterior,length,at}=trace;
  function pack(values, bits) {
    let packed=0n;
    for (let i=values.length-1;i>=0;i--) packed=(packed<<BigInt(bits))|BigInt(values[i]);
    return '0x'+packed.toString(16);
  }
  const rows=exterior.map(tape=>{
    let row=initial; const values=[row]; const mask=2**width-1;
    for(let t=0;t<length;t++) {
      const c=Number(center[t%center.length]), e=Number(tape[t]);
      row=(((row<<1)|c)^(row|((row+e*2**width)>>>1)))&mask;
      values.push(row);
    }
    if(row!==initial)throw Error('Paths must close at their common origin');
    return pack(values,width);
  });
  const bound=exterior.map(s=>pack([...s].map(Number),1));
  const blocked=exterior.map((tape,branch)=>{
    let row=initial;
    for(let j=0;j+1<length;j++) {
      const neighbor=(row>>>(width-1))&1, bit=Number(tape[j]);
      if(bit===1 && Number(tape[j+1])!==1-neighbor)return j;
      const c=Number(center[j%center.length]);
      row=(((row<<1)|c)^(row|((row+bit*2**width)>>>1)))&(2**width-1);
    }
    throw Error('The expected failed one-column extension is absent in branch '+branch);
  });
  const name='Signal'+center.length;
  const out=['import W51StripSignal','','namespace W51.'+name,'open W51.StripSignal','',
    'set_option maxRecDepth 100000','set_option maxHeartbeats 0','',
    'def blocks : Blocks :=',
    '  ⟨'+[width-1,length,center.length,at,pack([...center].map(Number),1),initial].join(',')+',',
    '    (fun b => if b then '+rows[1]+' else '+rows[0]+'),',
    '    (fun b => if b then '+bound[1]+' else '+bound[0]+')⟩','',
    'private def step (b : Bool) (j : Nat) : Prop :=',
    '  value blocks b (j+1)=W51.WideStrip.next blocks.n (color blocks j)',
    '    ((blocks.exterior b).testBit j) (value blocks b j)','',
    'private instance (b : Bool) (j : Nat) : Decidable (step b j) := by',
    '  unfold step','  infer_instance',''];
  function tree(b,start,n) {
    const name='table_'+b+'_'+start+'_'+n;
    let proof;
    if(n<=64) proof='by decide +kernel';
    else {
      const left=Math.floor(n/2), lo=tree(b,start,left), hi=tree(b,start+left,n-left);
      proof='W51.StripTemplates.join_checks (step '+b+') '+lo+' '+hi;
    }
    out.push('private theorem '+name+' : ∀ i : Fin '+n+', step '+b+' ('+start+'+i.val) :=',
      '  '+proof,'');
    return name;
  }
  const zero=tree('false',0,length), one=tree('true',0,length);
  out.push('theorem checked : Checked blocks := by',
    '  refine ⟨by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩',
    '  · intro b; cases b <;> decide +kernel','  · intro b; cases b <;> decide +kernel',
    '  · intro b j','    change step b j.val',
    '    have fit : j.val<'+length+' := by simpa only [blocks] using j.isLt',
    '    cases b with','    | false => simpa only [Nat.zero_add] using ('+zero+' ⟨j.val,fit⟩)',
    '    | true => simpa only [Nat.zero_add] using ('+one+' ⟨j.val,fit⟩)',
    '  · intro b; cases b <;> decide +kernel','','theorem aperiodic : ¬EventuallyPeriodic (masked blocks powers) :=',
    '  preserves_aperiodicity blocks checked powers powers_aperiodic','',
    'theorem blocked : ∀ b, Blocked blocks b (if b then '+blocked[1]+' else '+blocked[0]+') := by',
    '  intro b; cases b <;> decide +kernel','',
    '#print axioms checked','#print axioms aperiodic','#print axioms blocked','end W51.'+name,'');
  return out.join('\n');
}
