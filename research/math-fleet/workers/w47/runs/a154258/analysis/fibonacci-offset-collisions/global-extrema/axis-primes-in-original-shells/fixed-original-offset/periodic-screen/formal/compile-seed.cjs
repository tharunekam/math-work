function compileAxisSeed(base,ext){
 const parts=[],gates=[],modules={},man=[];let D=3n,ord=[0n],sq=[1n,2n],work=0,peak=0;
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 function pair(k,q){if(!k)return [0,1];const [a,b]=pair(Math.floor(k/2),q),x=a*((2*b-a+q)%q)%q,y=(a*a+b*b)%q;return k%2?[y,(x+y)%q]:[x,y]}
 function take(t,newD){const oldD=D,mult=newD/D,P=BigInt(t.period);if(newD%P||newD%D||mult<1n)throw Error("period");const fst=pair(t.period,t.q);if(fst[0]!==0||fst[1]!==1)throw Error("matrix period");
 const oldOrd=ord,oldSq=sq;let tested=0;function select(ls,s){const out=[];for(let j=0n;j<mult;j++)for(const r of ls){const h=r+D*j;tested++;const f=pair(Number(h%P),t.q)[0],val=s?t.m2+9-f*f:t.m2+2-f;if(val%t.q)out.push(h)}return out}
 ord=select(oldOrd,false);sq=select(oldSq,true);peak=Math.max(peak,tested);work+=tested;
 gates.push({idx:gates.length,q:t.q,a:t.m2,p:t.period,D:String(oldD),e:String(mult),next:String(newD),ord:ord.map(String),sq:sq.map(String),tested});D=newD}
 for(const t of base.selected){const P=BigInt(t.period);take(t,D/gcd(D,P)*P)}
 if(D!==BigInt(base.L)||ord.join()!==base.ordinary_indices.join()||sq.join()!==base.squared_indices.join())throw Error("base mismatch");
 for(const st of ext.steps){const next=BigInt(st.period);for(const t of st.additional)take(t,next);if(D!==next||ord.join()!==st.ordinary.join()||sq.join()!==st.square.join())throw Error("step mismatch")}
 const hdr="set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace A154258.AxisDoubling.Seed\nopen A154258.AxisDoubling\n\n";
 const nm=i=>String(i).padStart(3,"0"),snippet=(s)=>"["+s.join(",")+"]";
 let prior="SeedKernel";for(let j=0;j<gates.length;j+=12){const seg=gates.slice(j,j+12),k=parts.length,tag=String(k).padStart(2,"0"),mod="CertifiedAxisChunk"+tag;
 let lines="import "+prior+"\n\n"+hdr;if(!j)lines+="def labelsBase (sq : Bool) : List ℕ := if sq then [1,2] else [0]\n\n";
 for(const g of seg){const n=nm(g.idx);lines+="def gate"+n+" : Gate := ⟨"+g.q+","+g.a+","+g.p+"⟩\n";
 lines+="def labels"+n+" (sq : Bool) : List ℕ := if sq then "+snippet(g.sq)+" else "+snippet(g.ord)+"\n";
 const old=g.idx?"labels"+nm(g.idx-1):"labelsBase";
 lines+="private theorem step"+n+" {n : ℕ} (sq : Bool) (prev : n%"+g.D+"∈"+old+" sq)\n"+
 "    (allowed : gate"+n+".admits sq n) : n%"+g.next+"∈labels"+n+" sq := by\n"+
 "  apply filtered_step (D:="+g.D+") (e:="+g.e+") (old:="+old+" sq) (by decide) (by decide) gate"+n+" (by decide +kernel) (by decide) sq _ prev allowed\n"+
 "  cases sq <;> decide +kernel\n\n"}
 lines+="def gates"+tag+" : List Gate := ["+seg.map(g=>"gate"+nm(g.idx)).join(",")+"]\n\n";
 const old=j?"labels"+nm(j-1):"labelsBase",first=seg[0],last=seg.at(-1);
 lines+="theorem part"+tag+" {n : ℕ} (sq : Bool) (prev : n%"+first.D+"∈"+old+" sq)\n"+
 "    (ok : ∀ g∈gates"+tag+",g.admits sq n) : n%"+last.next+"∈labels"+nm(last.idx)+" sq := by\n";
 for(const [i,g]of seg.entries()){const n=nm(g.idx);lines+="  have u"+n+" := step"+n+" sq "+(i?"u"+nm(g.idx-1):"prev")+" (ok gate"+n+" (by decide +kernel))\n"}
 lines+="  exact u"+nm(last.idx)+"\n\nend A154258.AxisDoubling.Seed\n";modules[mod+".lean"]=lines;man.push(mod);parts.push(tag);prior=mod}
 const last=gates.at(-1);let final="import "+prior+"\n\n"+hdr+"def allChunks : List (List Gate) := ["+parts.map(p=>"gates"+p).join(",")+"]\n\n"+
 "theorem all_indices {n : ℕ} (sq : Bool) (original : n%3∈labelsBase sq)\n"+
 "    (ok : ∀ packet∈allChunks,∀ g∈packet,g.admits sq n) :\n"+
 "    n%"+last.next+"∈labels"+nm(last.idx)+" sq := by\n";
 for(let j=0;j<parts.length;j++){const tag=parts[j];final+="  have step"+tag+" := part"+tag+" sq "+(j?"step"+parts[j-1]:"original")+" (ok gates"+tag+" (by decide +kernel))\n"}
 final+="  exact step"+parts.at(-1)+"\n\n#print axioms all_indices\nend A154258.AxisDoubling.Seed\n";modules["CertifiedAxisSeed.lean"]=final;man.push("CertifiedAxisSeed");return {modules,order:man,stats:{gates:gates.length,parts:parts.length,period:String(D),ordinary:ord.map(String),square:sq.map(String),tested:work,peak,source_bytes:Object.values(modules).reduce((a,s)=>a+s.length,0)}}}

module.exports={compileAxisSeed};
