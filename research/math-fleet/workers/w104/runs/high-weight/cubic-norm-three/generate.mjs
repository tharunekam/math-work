import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const root=path.dirname(fileURLToPath(import.meta.url));
const packets=JSON.parse(fs.readFileSync(path.join(root,'packets.json'),'utf8'));
const manifest=JSON.parse(fs.readFileSync(path.join(root,'manifest.json'),'utf8'));
const out=path.join(root,'modules');fs.mkdirSync(out,{recursive:true});
function generateAnchor(packet,row,k){const mod=BigInt(packet.modulus_hex),n=packet.dimension,N=1n<<BigInt(n),mask=N-1n,red=mod^N;const xs=row.inputs_hex.map(BigInt),y=BigInt(row.output_hex),d=BigInt(row.exponent),ns='MathFleet.W104.OddFibres.'+k;
function mul(a,b){let r=0n;while(b){if(b&1n)r^=a;a<<=1n;if(a&N)a^=mod;b>>=1n}return r}
function pow(a,e){let r=1n;while(e){if(e&1n)r=mul(r,a);a=mul(a,a);e>>=1n}return r}
if(pow(2n,N)!==2n||!xs.every(x=>(pow(x,d)^pow(x^1n,d))===y)||new Set(xs).size!==packet.fibre_size)throw Error('invalid '+k);
const keys=new Set();for(const x of xs)for(const z of xs)if(x!==z)keys.add(x^z);const values=[...keys].sort((a,b)=>a<b?-1:1).map(x=>{let v=pow(x,mask-1n);if(mul(x,v)!==1n)throw Error('zero divisor');return '  | '+x+' => '+v});
let anchor='import PackedWitness\nnamespace '+ns+'\nopen MathFleet.W23.A401119 MathFleet.W104.PackedWitness\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 300000\ndef inputs : List Nat := ['+xs.join(', ')+']\ndef inverse : Nat → Nat\n'+values.join('\n')+'\n  | _ => 0\ntheorem model : packedPow '+n+' '+red+' 2 '+(n+1)+' '+N+' = 2 := by decide +kernel\ntheorem original_row : rowCheck '+n+' '+red+' '+n+' '+d+' '+y+' inputs inverse = true := by decide +kernel\n#print axioms model\n#print axioms original_row\nend '+ns+'\n';
let can='import '+k+'Anchor\nnamespace '+ns+'\nopen MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119\ntheorem original_field_lower_bound : '+xs.length+' ≤ diffUnif '+n+' '+d+' := by\n  have h := canonical_lower_bound '+n+' '+red+' '+n+' '+d+' '+y+' inputs inverse (by decide) (by decide) model original_row\n  have hc : inputs.toFinset.card = '+xs.length+' := by decide +kernel\n  exact hc ▸ h\n#print axioms original_field_lower_bound\nend '+ns+'\n';return [anchor,can]}

for(const m of manifest.filter(r=>r.shard===Number(process.env.SHARD))){
  const p=packets[m.packet],r=p.rows[m.row];
  if(r.exponent!==m.d||p.fibre_size!==m.lower_bound||p.dimension!==m.n)throw Error('manifest mismatch');
  const [a,c]=generateAnchor(p,r,m.name);
  fs.writeFileSync(path.join(out,m.name+'Anchor.lean'),a);
  fs.writeFileSync(path.join(out,m.name+'Canonical.lean'),c);
}
