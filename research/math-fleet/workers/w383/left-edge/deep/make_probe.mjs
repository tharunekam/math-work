// Generate small independent kernel-cost probes and the exact terminal phase table.
// The Node evaluator merely proposes the literals. The Lean checker proves their equalities.
import {writeFileSync} from 'node:fs';
const width=87868, T=117324, period=32, M=(1n<<BigInt(width))-1n;
const next=x=>((x<<2n)^((x<<1n)|x))&M, lit=x=>'0x'+x.toString(16);
const requested=new Set([0,512,1024,T-2048,T-1024,T,T+32]);
let x=1n, checkpoints=new Map(), marks=[];
for(let t=0;t<=T+32;t++){
 if(requested.has(t))checkpoints.set(t,x);
 if(t>=T&&t<T+32){const pair=[];for(let i=width-3;i>=0&&pair.length<2;i--)
   if(!((x>>BigInt(i))&1n)&&((x>>BigInt(i+2))&1n))pair.push(i);
   marks.push(pair);
 }
 x=next(x);
}
if(checkpoints.get(T)!==checkpoints.get(T+32))throw Error('claimed terminal period mismatch');
const values=['import DeepPrefixCore','namespace Rule30DeepPrefixProbe'];
for(const [t,v] of checkpoints)if(t!==T+32)values.push('def row'+t+' : Nat := '+lit(v));
values.push('end Rule30DeepPrefixProbe');writeFileSync('DeepPrefixValues.lean',values.join('\n')+'\n');
for(const [name,t,d] of [['Early',0,512],['Middle',T-2048,1024],['Terminal',T-1024,1024],['Cycle',T,32]]){
 const end=t+d===T+32?T:t+d;
 let src='import DeepPrefixValues\nnamespace Rule30DeepPrefixProbe\nopen Rule30DeepPrefix\n';
 src+='set_option maxRecDepth 200000 in\nset_option maxHeartbeats 0 in\n';
 src+='theorem checked'+name+' : iterate '+width+' '+d+' row'+t+'=row'+end+' := by decide +kernel\n';
 src+='end Rule30DeepPrefixProbe\n#print axioms Rule30DeepPrefixProbe.checked'+name+'\n';
 writeFileSync('DeepPrefix'+name+'.lean',src);
}
let m='import DeepPrefixValues\nnamespace Rule30DeepPrefixProbe\nopen Rule30DeepPrefix\n';
m+='def whitePins : Array Nat := #['+marks.map(p=>p[1]).join(',')+']\n';
m+='def blackPins : Array Nat := #['+marks.map(p=>p[0]).join(',')+']\n';
m+='abbrev marker (x i : Nat) : Prop := x.testBit i=false ∧ x.testBit (i+2)=true\n';
m+='set_option maxRecDepth 200000 in\nset_option maxHeartbeats 0 in\n';
m+='theorem marks : ∀p : Fin 32, let i:=whitePins.getD p.val 0; let j:=blackPins.getD p.val 0; let x:=iterate 87868 p.val row117324; 87835≤i ∧ i<j ∧ 87845≤j ∧ j+2<87868 ∧ marker x i ∧ marker x j := by decide +kernel\n';
m+='end Rule30DeepPrefixProbe\n#print axioms Rule30DeepPrefixProbe.marks\n';
writeFileSync('DeepPrefixMarks.lean',m);
