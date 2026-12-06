function drive(q,b,w){const out=[b?2:w?1:0];let v=b;for(let p of q){v^=Number(p!==0);out.push(v?2:p===2?1:0)}return out}
function choices(w,v){return w?[1-v]:[0,1]}
function parity(q){let z=0;for(const p of q)z^=Number(p!==0);return z}
function step(n,w){return (n>>1n)^(n|((n<<1n)|BigInt(w)))}
const results=[];for(const word of ["01","10","001","011","0011","0001","00101","01111111"]){const wall=t=>+word[t%word.length];let states=[[]],rows=[];for(let k=1;k<=10;k++){
let distinct=new Map;for(const s of states)for(const b of choices(wall(k-1),wall(k))) {let q=drive(s,b,wall(k-1));distinct.set(q.join(""),q)}states=[...distinct.values()];
let expected=new Map,firstRun=(u,k)=>{let x=BigInt(u),q=[];for(let t=0;t<192;t++){let b=Number(x&1n);if(wall(t)&&b===wall(t+1))return t<k?null:[q.join(""),t];if(t<k)q=drive(q,b,wall(t));x=step(x,wall(t))}return [q.join(""),null]};
for(let u=0;u<2**k;u++){let v=firstRun(u,k);if(!v)continue;if(expected.has(v[0])&&expected.get(v[0])!==v[1])throw Error("different futures in one class");expected.set(v[0],v[1])}
if(expected.size!==states.length)throw Error("finite-width realization failed");let maximum=0,unknown=0;for(const q of states){let p=q,first=null;for(let t=k;t<192;t++){const b=parity(p);if(wall(t)&&b===wall(t+1)){first=t;break}p=drive(p,b,wall(t))}if(!expected.has(q.join(""))||expected.get(q.join(""))!==first)throw Error("wrong class clock");if(first===null)unknown++;else maximum=Math.max(maximum,first)}
rows.push({width:k,classes:states.length,latest_witness:maximum,undecided_at_192:unknown})}results.push({driver:word,rows})}
console.log(JSON.stringify({scope:"all finite seeds of widths 1 through 10 for each listed driver; every generated class is realized",results},null,2));
