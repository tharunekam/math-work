import assert from 'node:assert/strict';
const S=1n<<60n, large=1n<<72n;
const s3=1051250311061909060391n,s5=945152969694934163780n;
assert(9n*s3>2n*large && 5n*s5>large);
const heavy=[{"p":"41","d":20,"T":40,"price":["946951298207122425","996031175949218381"]},{"p":"107","d":12,"T":72,"price":["914128577703984623","911122976309266950"]},{"p":"181","d":15,"T":90,"price":["764790807700677352","513757646957940167"]},{"p":"541","d":15,"T":90,"price":["563940050658534957","381433381962752461"]},{"p":"2161","d":40,"T":80,"price":["521419331434650573","526090884311292735"]},{"p":"2521","d":20,"T":120,"price":["542280031113875870","518462557047345229"]},{"p":"103681","d":24,"T":144,"price":["503296504668166609","284395442381480678"]}];
for(const row of heavy)if(!['41','107','181','541'].includes(String(row.p)))assert(row.price.every(x=>2n*BigInt(x)<S));
function fibonacci(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}
function phaseCaps(p,k){
 const rows=[],f=fibonacci(p,193);
 for(const [h,g] of phases(k)){
  const table=Array.from({length:p},()=>new Uint32Array(9));
  for(let i=0;i<15;i++)for(let j=0;j<15;j++){const r=(f[2*h+12*i]+f[2*g+12*j]**2)%p, tern=3*(i%3)+j%3,key=1<<(5*(i%5)+j%5);assert(!(table[r][tern]&key));table[r][tern]|=key;}
  rows.push(table.map(mat=>{
   let best=0;for(let a=0;a<9;a++)for(let b=0;b<a;b++){let twice=0,once=0;for(let v=0;v<25;v++){
    const bit=1<<v,z=Number(!!(mat[a]&bit))+Number(!!(mat[b]&bit));twice+=z===2;once+=z===1;
   }best=Math.max(best,2*Math.min(twice,5)+Math.min(once,Math.max(0,5-twice)));}
   return best;
  }));
 }
 return rows;
}
function coarse(p,k,q,maxHits){
 const f=fibonacci(p,12*2*q+12),bad=new Uint32Array(p);
 for(const [h,g] of phases(k))for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  const freq=new Uint8Array(p);for(let i=a;i<2*q;i+=2)for(let j=b;j<2*q;j+=2)freq[(f[2*h+12*i]+f[2*g+12*j]**2)%p]++;
  for(let r=0;r<p;r++)bad[r]+=freq[r]>maxHits;
 }
 return Math.max(...bad);
}
const cases=[],phase_arrays={};for(const p of [181,541])for(const k of [0,1]){const rows=phaseCaps(p,k),high=Math.max(...rows.flat());assert(high<=5);cases.push({p,parity:k,bilinear_numerator_over_10:high});phase_arrays[p+'-'+k]=rows;}
const exceptions=[];for(const k of [0,1]){const m=coarse(41,k,5,2),n=coarse(107,k,3,1);assert(m<=8&&n<=8);exceptions.push({parity:k,maximum_of_64_bad_labels_at_41:m,maximum_of_64_bad_labels_at_107:n});}
if(process.argv.includes('--full-phase-arrays'))console.log(JSON.stringify(phase_arrays));else console.log(JSON.stringify({heavy,independent_trace_caps:cases,exceptional_labels:exceptions,absolute_ternary:String(s3),absolute_quinary:String(s5),scale:String(large)}));
