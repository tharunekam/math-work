import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {verify} from '../verify-weight12-multisheet.mjs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
function q5Tail(opts={}){
 const den=1n<<80n,ceil=(a,b)=>(a+b-1n)/b,log2=n=>BigInt(n.toString(2).length-1),crt=n=>{let a=0n,b=1n;while(b**3n<=n)b*=2n;while(b>a+1n){const m=(a+b)/2n;if(m**3n<=n)a=m;else b=m;}return a;};
 const totals={},rows=[];for(const b of [1n,2n,5n,10n]){let sub=0n;for(let j=10;j<=64;j++){
 const h=b*3n**BigInt(j+1),T=2n*h,g=(b%2n?1n:2n),cg=crt(864n*g*g*h*h),idx=b+'-'+j,record=opts[idx],L=record?BigInt(record.bound):h-1n,ell=log2(L);
 const e=(b%2n?2n:1n)*h/3n,nn=(10n+7n*e)/(10n*ell),H=10n+7n*(log2(nn)+1n);let rec;
 const small=record?.candidates??[];let charges=0n;for(const p of small){const prod=48n*h*h/BigInt(p),cap=prod>cg?prod:cg;charges+=ceil(9n*den*cap,4n*h*h);}
 if(record){const cand=48n*h*h/L;rec=ceil(9n*den*nn*(cg>cand?cg:cand),4n*h*h);}
 else{const gterm=ceil(9n*den*nn*cg,4n*h*h);const recip=ceil(9n*48n*den*(3n*h-1n)*H,4n*2n*h*(h-1n)*10n);rec=gterm+recip;}
 const val=charges+rec;sub+=val;rows.push({b:String(b),j,T:String(T),floor_log2_lower_bound:String(ell),possible_large:String(nn),small_charge:String(charges),other_charge:String(rec),charge:String(val)});}
 totals[b]=String(sub);}
 const tail=ceil(6000n*den,3n**22n);const whole=Object.values(totals).reduce((a,x)=>a+BigInt(x),tail);return {totals,rows,remainder:String(tail),numerator:String(whole),denominator:String(den)};}
const trials=read('candidate-bounds.json'),cuts={};
assert.equal(trials.length,64);
for (const row of trials){
  const h=BigInt(row.b)*3n**BigInt(row.j+1),key=row.b+'-'+row.j;
  assert([1,2,5,10].includes(row.b)&&row.j>=10&&row.j<=25&&!Object.hasOwn(cuts,key));
  assert.equal(2n*h,BigInt(row.T));assert.equal(100000n*h,BigInt(row.bound));cuts[key]=row;
}
const finite=verify(read('base-input.json')),tail=q5Tail(cuts),num=BigInt(tail.numerator),D=BigInt(tail.denominator);
assert.equal(tail.rows.length,220);assert.equal(num,47778627033192251633615n);
const fractions=finite.map(x=>{
  const N=BigInt(x.total),L=BigInt(x.minimum_survivors),net=L*D-N*num,den=N*D;
  assert(net*10000n>BigInt(x.parity?693:319)*den);
  return {parity:x.parity,numerator:String(net),denominator:String(den)};
});
console.log(JSON.stringify({finite,tail,fractions},null,2));