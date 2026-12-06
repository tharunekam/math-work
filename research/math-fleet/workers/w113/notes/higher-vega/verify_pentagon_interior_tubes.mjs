import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const read = n => readFileSync(new URL(n, import.meta.url));
const parse = n => JSON.parse(read(n));
for (const [name, hash] of [["six-cuts-and-folds.json","7285dde2a30fc356d89c9ac4322c94803600ab2aee9f5fc0e46697a63050f9a7"],["pentagon-faces.json","2d939964e2c56eaf6d92c71f565595e28b94ada5a83aef9a63ddfb80660d3ffd"],["source-Erdos128-Vega16.lean","7c8663944199cc3efd5fcdd06e3752ea55c8a0c85dd03afe39664673506cd39e"]]) {
  if (createHash('sha256').update(read(name)).digest('hex') !== hash) throw Error('original source changed: '+name);
}
const table = read('pentagon-interior-tubes.json');
if (createHash('sha256').update(table).digest('hex') !== 'fa248a88814fc83cfc7b733a0e8181ea9e84dc2fd23f94bef12c6ef545a9e3bc') throw Error('changed proof');
function verify(rows,registry,table){
const V=Array.from({length:16},(_,i)=>i),T=Array.from({length:256},(_,t)=>[t>>4,t&15]),E=V.flatMap(i=>V.filter(j=>j<i&&((rows[i]>>j)&1)).map(j=>[i,j]));function need(q,why){if(!q)throw Error(why)}
const cyc=[];for(let m=0;m<65536;m++){const s=V.filter(k=>m&(1<<k));if(s.length===5&&s.every(i=>s.filter(j=>rows[i]&(1<<j)).length===2))cyc.push(m)}need(JSON.stringify(cyc)===JSON.stringify(registry.cycles)&&cyc.length===158&&E.length===41,'original graph or pentagons');
const make=(w,s,den)=>{const b=w.map((z,k)=>z-s[k]);need(w.reduce((a,b)=>a+b,0)===den&&s.every((z,k)=>Number.isInteger(z)&&z>=0&&b[k]>=0)&&s.reduce((a,b)=>a+b,0)*2===den,'invalid complementary half');
return [s,b,V.map(i=>V.reduce((a,j)=>a+((rows[i]>>j)&1)*s[j],0)),V.map(i=>V.reduce((a,j)=>a+((rows[i]>>j)&1)*b[j],0))]};
const polar=(x,y)=>{let t=0;for(let k=0;k<16;k++)t+=x[0][k]*y[2][k]+x[1][k]*y[3][k];return t};
const U=registry.uniform_masks.map(m=>T.map(([i,j])=>{const bit=k=>(m>>k)&1;return make(V.map(k=>25+4*((i===k)-(j===k))),V.map(k=>25*bit(k)+4*bit(j)*((i===k)-(j===k))),400)}));
const P=cyc.map((m,i)=>registry.cycle_half_base3[i].map(n=>make(V.map(v=>2*((m>>v)&1)),V.map(v=>Math.floor(n/3**v)%3),10)));need(U.length===34&&P.every(a=>a.length===10&&a.every(p=>polar(p,p)===8)),'wrong endpoint families');
const us=U.map(x=>{let g=0;for(let i=0;i<256;i++)for(let j=0;j<=i;j++)g=Math.max(g,polar(x[i],x[j]));return 25*g-320000});
const cp=P.map(pp=>pp.map(p=>U.map(us=>25*us.reduce((mx,s)=>Math.max(mx,polar(p,s)),0)-8000)));
const sizes={},exampleZero=[],nu=U.length;let cells=0,nrows=0,checks=0,nontrivial=0;
for(let i=0;i<cyc.length;i++)for(let j=0;j<i;j++){const k=i*(i-1)/2+j,raw=table[k],rp=Array.isArray(raw)?raw:[[raw,"1"]];const sums=[0n,0n,0n,0n];
for(const [code,ma]of rp){const r=BigInt(ma),u=code%nu,a=Math.floor(code/nu)%10,b=Math.floor(code/(10*nu));need(Number.isSafeInteger(code)&&code>=0&&code<nu*100&&r>0n,'invalid policy index/weight');
const controls=[us[u],cp[i][a][u],cp[j][b][u],25*polar(P[i][a],P[j][b])-200];for(let v=0;v<4;v++)sums[v]+=BigInt(controls[v])*r;nrows++}
need(sums.every(z=>z<=0n),'positive weighted mixed residual '+i+','+j);cells++;checks+=4;sizes[rp.length]=(sizes[rp.length]||0)+1;if(rp.length>1)nontrivial++}
need(table.length===cells&&cells===12403&&nontrivial===402,'incomplete full-dimensional pair family');
return {original_edges:E.length,cycle_centers:cyc.length,full_dimensional_two_cycle_hulls:cells,uniform_anchor_l1_radius:'1/50',uniform_transfer_capacity_denominator:400,
 literal_balanced_perturbed_uniform_selectors:34*256,literal_balanced_cycle_selectors:158*10,uniform_pair_checks:34*32896,cycle_uniform_mixed_checks:158*10*34*256,
 tested_rational_mean_inequalities:checks,positive_portfolio_rows:nrows,portfolio_size_distribution:sizes,combined_unordered_upper:'1/25',individual_unordered_upper:'1/50'};
}
console.log(JSON.stringify(verify(parse('six-cuts-and-folds.json').rows, parse('pentagon-faces.json'), JSON.parse(table)),null,2));
