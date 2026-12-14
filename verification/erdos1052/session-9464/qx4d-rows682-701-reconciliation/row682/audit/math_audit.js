
function auditMath682(files,original,parseNatural) {
 const by=new Map(files.map(x=>[x.path,x])),checks=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 const txt=p=>by.get(p).text,root="prepared/source/lemmas/E1052SessionQx4d/Row682/",C=txt(root+"Cursors.lean"),F=txt(root+"Final.lean"),contract=txt("prepared/source/Row682Contract.lean");
 const data=parseNatural(txt("prepared/source/row682-cursors.json")),gm=JSON.parse(txt("prepared/source/row682-generated-manifest.json")),N=gm.segments;
 const certs=[...original.matchAll(/0x[0-9a-f]+/g)].map(x=>x[0]);ck("two identical original packed certificate literals",certs.length===2&&certs[0]===certs[1]);
 const hex=certs[0],packed=BigInt(hex),cut=2n**(packed%128n);
 const natural=x=>typeof x==="bigint"&&x>=0n;
 const same=(a,b)=>{if(typeof a!==typeof b)return false;if(Array.isArray(a))return Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>same(x,b[i]));if(a&&typeof a==="object")return Object.keys(a).sort().join()===Object.keys(b).sort().join()&&Object.keys(a).every(k=>same(a[k],b[k]));return a===b;};
 ck("exact original parameters as natural integers",data.row===682n&&data.w===16381n&&data.e===53n&&data.mode==="ordinary"&&data.position===504n&&data.packed===packed&&data.session_id==="sess-20261214-0559-qx4d");
 ck("exact cutoff exponent and value",packed%128n===47n&&cut===140737488355328n&&data.cutoff===cut);
 ck("full terminal metadata",data.complete===true&&data.actions===704n&&data.chunk_fuel===32n&&data.cursors.length===N+1&&N===23);
 let word=packed>>7n,digits=[];
 while(word>0n){if(word&1n){digits.push(8n);word>>=1n;}else{digits.push(word&2n?1n:0n);word>>=2n;}}
 let expanded=0n;for(let i=digits.length-1;i>=0;i--)expanded=digits[i]+9n*expanded;
 ck("independent original bit expansion",digits.length===704&&data.cursors[0][1]===expanded);
 const counts=Object.fromEntries([0n,1n,8n].map(x=>[String(x),digits.filter(d=>d===x).length]));
 ck("exact encoded digit counts",counts["0"]===44&&counts["1"]===270&&counts["8"]===390&&JSON.stringify(counts)===JSON.stringify(gm.action_counts));
 ck("exact original initial full frontier",same(data.cursors[0],[[[55n,{lower:2048n,tags:[31n,223n,607n],ratio:[1n,1n]}]],expanded]));
 ck("exact final full terminal",same(data.cursors[N],[[],0n]));
 let stateCount=0,noneCount=0;
 for(let i=0;i<data.cursors.length;i++){
  const c=data.cursors[i];ck("cursor "+i+" exact pair shape",Array.isArray(c)&&c.length===2&&Array.isArray(c[0])&&natural(c[1]));
  ck("cursor "+i+" exact expanded suffix",c[1]===expanded/(9n**BigInt(Math.min(i*32,704))));
  ck("cursor "+i+" pending count binding",c[0].length===gm.pending_counts[i]);
  ck("cursor "+i+" no premature empty frontier",i===N||c[0].length>0);
  for(let j=0;j<c[0].length;j++){
   const item=c[0][j];ck("cursor "+i+" item "+j+" shape",Array.isArray(item)&&item.length===2&&natural(item[0]));
   if(item[1]===null){noneCount++;continue;}stateCount++;
   const s=item[1];ck("cursor "+i+" state "+j+" exact fields",Object.keys(s).sort().join(",")==="lower,ratio,tags"&&natural(s.lower)&&Array.isArray(s.tags)&&s.tags.every(natural)&&Array.isArray(s.ratio)&&s.ratio.length===2&&s.ratio.every(natural));
  }
 }
 function literalCursor(text) {
  let p=0;
  const ws=()=>{while(/\s/.test(text[p]??"")&&p<text.length)p++;};
  const lit=s=>{ws();if(text.slice(p,p+s.length)!==s)throw Error("Cursor literal token "+s+" at "+p);p+=s.length;};
  const nat=()=>{ws();const m=/^(0|[1-9]\d*)/.exec(text.slice(p));if(!m)throw Error("Cursor natural at "+p);p+=m[0].length;return BigInt(m[0]);};
  const list=f=>{lit("[");let xs=[];ws();if(text[p]!=="]"){xs.push(f());ws();while(text[p]===","){lit(",");xs.push(f());ws();}}lit("]");return xs;};
  const state=()=>{lit("⟨");const lower=nat();lit(",");const tags=list(nat);lit(",");lit("⟨");const num=nat();lit(",");const den=nat();lit("⟩");lit("⟩");return{lower,tags,ratio:[num,den]};};
  const item=()=>{lit("(");const depth=nat();lit(",");ws();let s;if(text.slice(p,p+4)==="none"){lit("none");s=null;}else{lit("some");s=state();}lit(")");return[depth,s];};
  lit("(");const pending=list(item);lit(",");const code=nat();lit(")");ws();if(p!==text.length)throw Error("Trailing cursor syntax");return[pending,code];
 }
 const matches=[...C.matchAll(/def cursor(\d{2}) : Cursor :=\s*([\s\S]*?)(?=\ntheorem |\ndef |\nend )/g)];
 ck("exact literal cursor declaration inventory",matches.length===N+1);
 for(let i=0;i<=N;i++){ck("cursor declaration ordered "+i,matches[i][1]===String(i).padStart(2,"0"));ck("complete literal cursor equality "+i,same(literalCursor(matches[i][2].trim()),data.cursors[i]));}
 const norm=s=>s.replaceAll("WitegRejectedCover.","").replaceAll("WitegNumericInstructions.","").replaceAll("WitegForest.","").replaceAll("Mode.ordinary",".ordinary").replace(/\s+/g,"");
 const theoremType=(text,name)=>{const m=new RegExp("\\btheorem\\s+"+name+"\\s*:\\s*([\\s\\S]*?)\\s*:=").exec(text);if(!m)throw Error("Missing exact declaration "+name);return m[1];};
 for(const [name,exact]of [["position","position_exact"],["accepted","accepted_exact"],["closed","closed_exact"]]){
  const t=theoremType(original,name);ck("Final original exact "+name,norm(theoremType(F,name))===norm(t));ck("independent original exact "+name,norm(theoremType(contract,exact))===norm(t));
 }
 const n=s=>s.replace(/\s+/g,"");
 ck("original full initial theorem",n(theoremType(C,"initial"))===n("cursor00 = ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)], WitegNumericInstructions.expand ("+hex+" >>> 7))"));
 ck("original exact cutoff theorem",n(theoremType(C,"cutoff_exact"))===n("2 ^ ("+hex+" % 128) = "+cut));
 ck("full state and code retained by residual",n(C).includes(n("def rowResidual (c : Cursor) : Option Nat := residual WitegSingleExceptions.filter (WitegRawTerminals.valueAt (makeConfig 16381 53 .ordinary).tailCap (WitegDyadicFast.fastTable 16381 53 "+cut+")) (makeConfig 16381 53 .ordinary) c.1 c.2")));
 const comp=txt("prepared/source/lemmas/H3ResidualF2f3/Composition.lean");
 ck("unchanged original four guard premises",n(comp).includes(n("theorem test_of_residual (mode : Mode) (w cell : Nat) (valid : (makeConfig w 53 mode).valid = true) (positive : 0 < w) (cutoff : 4 < 2 ^ (cell % 128)) (denominator : 0 < (makeConfig w 53 mode).tailCap.den)")));
 const acceptedBody=F.split("theorem accepted :")[1].split("theorem closed :")[0].split(":= by")[1];
 ck("exact packed residual bridge and four native guard proofs",n(acceptedBody)===n("apply test_of_residual .ordinary 16381 "+hex+" · decide +kernel · decide +kernel · decide +kernel · decide +kernel · rw [cutoff_exact] have h := residual_closed rw [initial] at h exact h"));
 ck("residual theorem exact source endpoint",n(theoremType(F,"residual_closed"))===n("rowResidual cursor00 = some 0"));
 for(let i=0;i<N;i++){
  const id=String(i).padStart(2,"0"),next=String(i+1).padStart(2,"0"),src=txt(root+"Segment"+id+".lean");
  ck("segment "+id+" exact full cursor type",n(theoremType(src,"segment"+id))===n("checkSegment WitegSingleExceptions.filter 16381 53 .ordinary "+cut+" 32 cursor"+id+" cursor"+next+" = true"));
  ck("segment "+id+" strict kernel decision",src.includes("= true := by decide +kernel"));
  ck("segment "+id+" imported by Final",F.includes("import lemmas.E1052SessionQx4d.Row682.Segment"+id+"\n"));
  ck("segment "+id+" chained with original residual parameters",n(F).includes(n("checkSegment_preserves_residual WitegSingleExceptions.filter 16381 53 .ordinary "+cut+" 32 cursor"+id+" cursor"+next+" segment"+id)));
 }
 ck("all segment composition applications and terminal reduction",F.split("checkSegment_preserves_residual").length-1===N&&F.includes("_ = some 0 := rfl"));
 const declared=(src)=>[...src.matchAll(/^(?:def|theorem|opaque|axiom|abbrev|instance)\s+(\S+)/gm)].map(x=>x[1]);
 ck("Cursors only expected declarations",JSON.stringify(declared(C))===JSON.stringify([...Array.from({length:N+1},(_,i)=>"cursor"+String(i).padStart(2,"0")),"initial","cutoff_exact","rowResidual"]));
 ck("Final only expected declarations",JSON.stringify(declared(F))===JSON.stringify(["residual_closed","position","accepted","closed"]));
 for(let i=0;i<N;i++){const id=String(i).padStart(2,"0");ck("segment "+id+" only expected declaration",JSON.stringify(declared(txt(root+"Segment"+id+".lean")))===JSON.stringify(["segment"+id]));}
 for(const f of files.filter(x=>x.path.startsWith(root)&&x.path.endsWith(".lean"))){
  ck(f.path+" no syntax replacement",!/\b(?:notation|macro|syntax|initialize|opaque|axiom|abbrev|instance|native_decide|ofReduceBool|skipKernelTC)\b/.test(f.text));
  ck(f.path+" retained prior credit",f.text.includes("f2f3")&&f.text.includes("session7a76")&&f.text.includes("sessionqx4d")&&f.text.includes("All prior authors retain credit"));
 }
 const zeroTail=data.cursors.map((c,i)=>({i,pending:c[0].length,zero:c[1]===0n})).filter(x=>x.zero&&x.pending>0);
 ck("zero-code nonempty tail actually included",zeroTail.length===1&&zeroTail[0].i===22&&zeroTail[0].pending===7&&data.cursors[23][0].length===0);
 return{status:"PASS",checks,statistics:{segments:N,cursors:N+1,encoded_actions:digits.length,action_counts:counts,states:stateCount,none_states:noneCount,cutoff_exponent:Number(packed%128n),cutoff:String(cut),zero_code_pending_cursors:zeroTail,semantic_endpoint:"E1052SessionQx4d.Row682.closed",original_table_index:504,base:16381,mode:"ordinary",exponent:53}};
}
