'use strict';
const eq=require('./sparse-equality.js'), lazy=require('./lazy-floor-machines.js'), f=require('./floor-lift.js');
const check=(ok,msg)=>{if(!ok)throw Error(msg);};
const plus=eq.periodic(2,[1]);
const alt=eq.table({start:0,terminal:[1,1],digits:[[[1,1],[1,-1]],[[1,1],[1,1]]]});
const word=[1,-1,0,1,-1,0,1,-1,1,0,-1,1,0,-1,1,0,0,0,0,0,0,0,0,0];
const four=[alt,alt,plus,alt];
const positive=eq.equalProduct(2,four,eq.periodic(2,word));
check(positive.status==='equal','positive calibration');
const changed=word.slice();changed[7]*=-1;
const corrupted=eq.equalProduct(2,four,eq.periodic(2,changed));
check(corrupted.status==='different'&&corrupted.actual==='-1'&&corrupted.target==='1','changed period');
const tm=eq.table({start:0,terminal:[1],digits:[[[0,1],[0,-1]]]});
const eight=[plus,tm,plus,plus,tm,plus,plus,plus], inp=lazy.input(2,eight,plus);
for(let n=0;n<121;n++) {
 const direct=f.firstSign(n,(k,j)=>lazy.evaluate(eight[k-2],2,j),()=>1);
 check(lazy.evaluate(inp.rows[0],2,n)===direct,'lazy floor composition');
}
const nine=eq.equalProduct(2,inp.rows,inp.target);
check(nine.status==='different','expected nonflat specific tuple');
const N=Number(nine.degree);
let series=Array(N+1).fill(0n);series[0]=1n;
for(const [i,row]of inp.rows.entries()){
 const out=Array(N+1).fill(0n);
 for(let t=0;t*(i+1)<=N;t++){
   const v=BigInt(lazy.evaluate(row,2,t));
   for(let n=t*(i+1);n<=N;n++)out[n]+=v*series[n-(i+1)*t];
 }
 series=out;
}
check(String(series[N])===nine.actual && String(lazy.evaluate(inp.target,2,N))===nine.target,'integer witness');
const limited=eq.equalProduct(2,four,eq.periodic(2,word),{rank:2});
check(limited.status==='incomplete','budget is not a verdict');
console.log(JSON.stringify({positive_four:positive,changed_target:corrupted,
 signed_rows_nine:nine,first_formula_checked_through:120,tiny_budget:limited},null,2));
