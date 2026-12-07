// Run with Node 20+ beside bare-sextic-certificates.json.
// Products are in the prime field F3. No Gaussian elimination is used.
import {readFileSync} from "node:fs";

const source = JSON.parse(readFileSync(new URL("./bare-sextic-certificates.json", import.meta.url)));
const rows = ["010000","000010","211222","001000","100000","011111","000000","000100","000001"];
const phases = [2,2,0,2,0,1,0,0,1];
const triples = "018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470".split(" ");
const digits = n => Array.from({length:7}, (_,i) => Math.floor(n/3**i)%3);
const encode = x => x.reduce((a,b,i) => a+b*3**i,0);
const add = (a,b) => encode(digits(a).map((v,i) => (v+digits(b)[i])%3));
const neg = a => add(a,a);
const native = new Map(), longTotals=[];
function check(condition,message){if(!condition)throw Error(message);}
function put(d,t){
  check(!native.has(d) && !native.has(neg(d)),"duplicate native direction");
  native.set(d,t); native.set(neg(d),t);
}
put(1,0);
for(const triple of triples){
  let [x,y,z] = [...triple].map((c,j) => 3*parseInt(rows[+c],3)+(phases[+c]+Number(j===2))%3);
  let t = add(x,add(y,z));
  longTotals.push(t);
  for(const [a,b] of [[x,y],[x,z],[y,z]])put(add(a,neg(b)),t);
}
check(native.size===218,"original signed direction count");
check(source.source==="b64214ec2bc8459016e98b38bdd3a4be5cb333ce" && source.specimen===323,"catalogue identity");

const fibres = new Map();
for(let p=3;p<2187;p+=3){
  if(p>neg(p) || [0,1,2].some(j=>!native.has(p+j)))continue;
  fibres.set(p,add(native.get(p),add(native.get(p+1),native.get(p+2))));
}
check(JSON.stringify([...fibres])===JSON.stringify(source.horizontal_fibres),"physical fibre list");
check(fibres.size===36 && source.dual_fibre_weights.length===7,"fibre count");
let dualChecks=0;
for(const [j,W] of source.dual_fibre_weights.entries()){
  check(new Set(W.map(([p])=>p)).size===W.length,"duplicate fibre");
  check(W.every(([p,a])=>fibres.has(p) && (a===1 || a===2)),"weight domain");
  const coeffs=[[0,0,0,0,0,0]];
  for(let i=0;i<6;i++)for(let k=i;k<6;k++){
    let powers=Array(6).fill(0);powers[i]++;powers[k]++;coeffs.push(powers);
  }
  for(const e of coeffs){
    const sum = W.reduce((s,[p,a])=>s+a*digits(p/3).slice(0,6).reduce((v,x,i)=>v*x**e[i],1),0);
    check(sum%3===0,"even-quadratic annihilator");dualChecks++;
  }
  for(let k=0;k<7;k++){
    const sum = W.reduce((s,[p,a])=>s+a*digits(fibres.get(p))[k],0);
    check(sum%3===Number(k===j),"dual unit output");dualChecks++;
  }
}
const terms=source.sextic_coefficients, monomials=new Set();
for(const [p,c] of terms){
  check(Number.isInteger(p)&&p>=0&&p<2187&&!monomials.has(p),"bad exponent");
  monomials.add(p);
  const degree=digits(p).reduce((s,z)=>s+z,0);
  check(degree%2===0 && degree<=6 && Number.isInteger(c)&&c>0&&c<2187,"degree or coefficient");
}
native.set(0,0);
for(const [p,t] of native){
  const x=digits(p), value=Array(7).fill(0);
  for(const [e,c] of terms){
    const a=digits(e).reduce((s,n,i)=>s*x[i]**n%3,1);
    const y=digits(c);for(let i=0;i<7;i++)value[i]=(value[i]+a*y[i])%3;
  }
  check(encode(value)===t,"sextic interpolant");
}

const moments=[];
let momentChecks=0;
for(let i=0;i<7;i++)for(let j=i;j<7;j++){
  const r=Array(7).fill(0),physical=Array(7).fill(0);
  for(const t of longTotals){
    const y=digits(t);
    for(let k=0;k<7;k++)r[k]=(r[k]+y[i]*y[j]*y[k])%3;
  }
  for(const [d,t] of native){
    const z=digits(d),y=digits(t);
    for(let k=0;k<7;k++)physical[k]=(physical[k]+z[i]*z[j]*y[k])%3;
  }
  check(r.every((a,k)=>a===physical[k]),"signed moment coordinate");
  moments.push(r); momentChecks+=7;
}
for(let a=1;a<2187;a++){
  const y=digits(a);
  check(moments.some(r=>r.reduce((s,b,j)=>s+b*y[j],0)%3!==0),"nonzero projected degree-twelve coefficient");
}
console.log(JSON.stringify({bare_zero_extension_moments:momentChecks,bare_zero_extension_degree:12,dual_identities:dualChecks,interpolant_terms:terms.length,physical_signed_points:native.size,scalar_projections:3**7-1,minimum_interpolation_degree:6}));
