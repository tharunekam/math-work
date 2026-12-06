// Reuse the independently certified 21-field CRT counter with stronger
// full-signature survivor measures. Run from consecutive-periods, with the
// conditional-prefix directory and dyadic-tail-repair result beside it.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function fixed(path,expected){const b=readFileSync(path);if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==expected)throw Error('wrong input: '+path);return b.toString()}
const src=fixed('three-exception-rare-residues.mjs','4ab86b1ca112d4789106a9a285abe9115b6dbe1f');
const leaves=JSON.parse(fixed('conditional-prefix/conditional-prefix-results.json','3b82aaa85ed069c8ecdf5b03ed1044590885e28e'));
const joint=JSON.parse(fixed('normalized-dyadic-sharpen.json','d80b6a4598cc959d560b4a284718f2bb6e9eadf2'));
const tail=JSON.parse(fixed('dyadic-tail-repair/results.json','b22e280ddc202635c473a4bcebfb937d6da16c91'));
const den=1n<<60n;
const shifts=leaves.receipts.map((rows,k)=>{
 const [a,b]=tail.periods.map(r=>r.individual_grid_caps[k]);
 const gain4=18n*670220511199830n-BigInt(a)*den/4096n**2n;
 const gain6=15n*878237318474622n-15n*BigInt(b)*den/2048n**2n;
 return rows.map(([par,s,target,leaf,n],sig)=>{
  if(par!==k||s!==sig||leaf<target||!(n>0))throw Error('unverified signature');
  const extra=BigInt(Math.max(0,leaf-joint.prefix[k].lower))*den/262144n;
  return Number((extra+gain4+gain6)*4096n/den);
 });
});
const anchor='const reduction=allSecond(values)';
if(src.split(anchor).length!==2)throw Error('counter version');
const updated='values[4]={...values[4],binary_prefix_lower:'+JSON.stringify(shifts.map(r=>r.map(x=>1112+x)))+'};\n'+anchor;
const code=src.replace(anchor,()=>updated);
await import('data:text/javascript;base64,'+Buffer.from(code).toString('base64'));

