function auditLiteral(source) {
 const top=10**21,prefixes=new Map(),groups=new Map(),charts=new Map(),seen=new Map();
 const check=(v,msg)=>{if(!v)throw Error(msg)};
 const bound=s=>s==='CaseBound'?top:Number(s);
 const tuple=(fs,r,p,z)=>JSON.stringify([fs,r,p,z]);
 const number=fs=>fs.reduce((a,[p,e])=>a*BigInt(p)**BigInt(e),1n);
 const divisorSum=fs=>fs.reduce((a,[p,e])=>a*((BigInt(p)**BigInt(e+1)-1n)/(BigInt(p)-1n)),1n);
 const minimum=(p,r)=>Array.from({length:r},(_,i)=>BigInt(p+2*i)).reduce((a,b)=>a*b,1n);
 for(const m of source.matchAll(/^private abbrev (p\d+) : Coordinates := \[([^\n]*)\]$/gm))prefixes.set(m[1],[...m[2].matchAll(/\((\d+),(\d+)\)/g)].map(x=>[+x[1],+x[2]]));
 for(const m of source.matchAll(/^private abbrev blocks(\d+) : List Block :=\n  \[([^\n]*)\]\n\nprivate theorem group(\d+) : BlocksClosed CaseBound blocks(\d+) :=\n  blocksF9_sound \(K := (\d+)\) \(lg := 16\) \(by decide \+kernel\)/gm)){
   check(m[1]===m[3]&&m[1]===m[4],'group binding');const entries=[...m[2].matchAll(/\((\d+),(p\d+),(\d+),(CaseBound|\d+)\)/g)].map(x=>({fs:prefixes.get(x[2]),r:+x[1],p:+x[3],z:bound(x[4]),K:+m[5]}));check(entries.length>0&&!entries.some(x=>!x.fs),'group contents');groups.set('group'+m[1],entries)
 }
 function expr(s) {
   const raw=s.replace(/\(by decide \+kernel\)/g,'KERNEL').replace(/\(by decide\)/g,'DECIDE').match(/\(|\)|[\w]+/g);let i=0;
   function step(){const curr=raw[i++];if(curr!=='(')return curr;const out=[];while(raw[i]!==')'){check(i<raw.length,'unterminated');out.push(step())}i++;return out}
   const v=step();check(i===raw.length,'trailing syntax');return v;
 }
 function verify(t,fs,r,p,z){
  if(typeof t==='string'){check(charts.get(t)===tuple(fs,r,p,z),'lemma '+t);return}
  const [op,a,b,c]=t;
  if(op==='useBlock'){const row=groups.get(a)?.[+b];check(row&&tuple(row.fs,row.r,row.p,row.z)===tuple(fs,r,p,z),'leaf '+a+'/'+b);const k=a+'/'+b;check(!seen.has(k),'duplicate '+k);seen.set(k,row);return}
  if(op==='joinRanges'){const mid=+a;check(t.length===4&&p<mid&&mid<z,'middle');verify(b,fs,r,p,mid);verify(c,fs,r,mid,z);return}
  if(op==='rangeClosed_of_nodeClosed'){check(JSON.stringify(a)===JSON.stringify(['nodeClosed_of_nondeficient','DECIDE','KERNEL'])&&r>0&&divisorSum(fs)>=2n*number(fs),'core');return}
  check(op==='primeRange'&&a==='DECIDE'&&p%2&&z===p+2&&r>1,'prime');let tail=b,e=1;
  while(tail[0]==='countExponent'){check(tail.length===3,'exponent');verify(tail[1],[...fs,[p,e]],r-1,p+2,top);tail=tail[2];e++}
  check(JSON.stringify(tail)===JSON.stringify(['endExponents','DECIDE','KERNEL']),'termination');
  check(number(fs)*BigInt(p)**BigInt(e)*minimum(p+2,r-1)>=BigInt(top),'large');
 }
 for(const m of source.matchAll(/^private theorem (subrange\d+|threeOrder\d+) : CaseRange (p\d+) (\d+) (CaseBound|\d+) (\d+) :=\n  ([^\n]+)$/gm)){
   const fs=prefixes.get(m[2]),p=+m[3],z=bound(m[4]),r=+m[5];check(fs,'prefix');verify(expr(m[6]),fs,r,p,z);charts.set(m[1],tuple(fs,r,p,z))
 }
 const all=source.match(/^private theorem allNine :[^\n]+\n  ([^\n]+)$/m);check(all,'allNine');
 const ns=[...all[1].matchAll(/nextThree threeOrder(\d+) /g)].map(m=>+m[1]);check(ns.length===26&&ns.every((n,i)=>n===i+1&&charts.get('threeOrder'+n)===tuple([[3,n]],8,5,top)),'three order split');
 check(all[1].includes('rangeClosed_exp_of_size (fs := []) (p := 3) (E := 27) (P := 5) (stop := CaseBound) (r := 8) (by decide) (by decide +kernel)')&&3n**27n*minimum(5,8)>=BigInt(top),'three large tail');
 check(seen.size===[...groups.values()].reduce((a,ls)=>a+ls.length,0),'unused arithmetic');
 return {blocks:[...seen.values()],groups:groups.size,prefixes:prefixes.size,charts:charts.size,positiveOrders:26};
}
module.exports = {auditLiteral};
