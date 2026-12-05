'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const helpers=require('../../../../reflection/build-cases.cjs'),{rawLRAT}=require('./search.cjs');
function widthFormula(n,second,includeWindow=true){const cap=12,gate=(i,k)=>k===0?1950:i===0?1951:140+(i-1)*13+k-1,T=1950,F=1951,rows=[],types=[];function add(c,type){const s=[...new Set(c)];if(s.some(x=>s.includes(-x)))return;rows.push(s);types.push(type)}for(let d=1;2*d<n;d++)for(let a=0;a+2*d<n;a++)add([-(1+a),-(1+a+d),-(1+a+2*d)],'red');for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++)add(Array.from({length:17},(_,j)=>a+j*d+1),'blue');for(let i=1;i<=n;i++)for(let k=1;k<=13;k++){const o=gate(i-1,k),below=gate(i-1,k-1),q=gate(i,k),red=i;add([-o,q],'prefix-up');add([-red,-below,q],'increment');add([-q,o,red],'prefix-down');add([-q,o,below],'predecessor')}
 if(includeWindow)for(let [w,b]of [[17,1],[34,2],[51,3],[62,4],[73,5],[85,6],[102,8]])for(let s=0;s+w<=n;s++)for(let k=0;k<=12;k++)add([-gate(s,k),k+b<=13?gate(s+w,k+b):F],'window');
 add([T],'true');add([-F],'false');add([-gate(n,13)],'at-most-twelve');add([1],'initial-red');for(let i=1;i<second;i++)add([-1-i],'earlier-blue');add([second+1],'second-red');
 const patterns=[[0,16,33,38,55,62,71,84,88,93,107,122],[0,17,32,46,51,55,68,77,84,101,106,123]];for(const z of patterns)if(z[1]===second)add(z.map(x=>-x-1),'excluded-pattern');return {rows,types,variables:F,first:second,window:includeWindow}}
function generate(dir,budget=150000){
 const f=widthFormula(135,1,false),q=rawLRAT(f.rows,f.variables,budget,helpers);if(q.outcome!==20)throw Error('unclosed physical threshold');
 const body=q.steps.map((a,i)=>(f.rows.length+i+1)+' '+a.c.join(' ')+' 0 '+a.h.join(' ')+' 0').join('\n')+'\n';
 const info={width:135,sourceRows:f.rows.length,variables:f.variables,steps:q.steps.length,hints:q.hints,conflicts:q.conflicts,bytes:Buffer.byteLength(body),SHA256:crypto.createHash('sha256').update(body).digest('hex')};
 const pack=q.steps.map(s=>'('+helpers.pack(s.c.map(x=>2*Math.abs(x)+(x<0?1:0)),12)+','+helpers.pack(s.h,20)+')'),decs=[],names=[];
 for(let j=0;j<pack.length;j+=80){names.push('w'+j);decs.push('private def w'+j+' : Array (Nat × Nat) := #[\n  '+pack.slice(j,j+80).join(',\n  ')+'\n]')}
 const root='import FirstWidthRaw\nnamespace Green17FirstZero.Width135\nopen Std.Tactic.BVDecide.LRAT\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+decs.join('\n\n')+'\nprivate def tape : Array IntAction := expand #['+names.join(',')+']\ntheorem checked : (sourceAt 135).Unsat := by\n  exact check_sound tape _ (by decide +kernel)\n#print axioms checked\nend Green17FirstZero.Width135\n';
 fs.mkdirSync(dir,{recursive:true});fs.writeFileSync(path.join(dir,'Width135.lean'),root);fs.writeFileSync(path.join(dir,'Width135.lrat'),body);fs.writeFileSync(path.join(dir,'Width135.json'),JSON.stringify(info,null,2)+'\n');fs.writeFileSync(path.join(dir,'Width135.cnf'),'p cnf '+f.variables+' '+f.rows.length+'\n'+f.rows.map(row=>row.join(' ')+' 0').join('\n')+'\n');console.log(JSON.stringify(info))}
if(require.main===module)generate(process.argv[2],Number(process.argv[3]||150000));
module.exports={widthFormula,generate};
