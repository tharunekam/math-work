function checkFractionalRounding(){
 const out={packet_rows:0,formal_signed_words:0,rational_cell_masses:0,assigned_absolute_labels:0,protected_principal_tests:0,maximum_column_mass_fraction:0};
 const g=64,den=6*g**3;
 function F(n){if(n<=0)return 0;if(n>=3*g)return den;
   const cube=x=>Math.max(x,0)**3;return cube(n)-3*cube(n-g)+3*cube(n-2*g)-cube(n-3*g)}
 for(const sites of [[0,2,3,7],[1,3,9,10,14],[3,4,6,8,10,15]]){
  const n=sites.length,words=[];
  function rec(v,i,budget){if(i===n){if(v.find(x=>x!==0)>0)words.push(v.slice());return}
    for(let k=-budget;k<=budget;k++){v.push(k);rec(v,i+1,budget-Math.abs(k));v.pop()}}
  rec([],0,3);
  const all=new Map(),jobs=[];
  for(const w of words){
    const neg=w.reduce((a,x)=>a+Math.max(-x,0),0);
    const base=w.reduce((a,x,i)=>a+x*sites[i],0),left=base-neg;
    const minAbs=Math.min(Math.abs(left),Math.abs(left+3)),maxAbs=Math.max(Math.abs(left),Math.abs(left+3));
    const lo=(left<=0&&left+3>=0)?1:g*minAbs+1, hi=g*maxAbs;
    let mass=0,L=Infinity,R=-Infinity;
    for(let m=lo;m<=hi;m++){
      const t=F(m-left*g)-F(m-1-left*g)+F(-m+1-left*g)-F(-m-left*g);
      if(!t)continue;if(t<0)throw Error("negative mass");mass+=t;
      all.set(m,(all.get(m)||0)+t);L=Math.min(m,L);R=Math.max(m,R);out.rational_cell_masses++;
    }
    if(mass!==den)throw Error("row mass");
    jobs.push({w,base,L,R});out.formal_signed_words++;
  }
  for(const v of all.values()){if(v>den)throw Error("column overflow");out.maximum_column_mass_fraction=Math.max(v/den,out.maximum_column_mass_fraction)}
  const used=new Set(),tau=new Map();
  for(const {w,base,L,R} of jobs.sort((x,y)=>x.R-y.R||x.L-y.L)){
    let m=L;while(used.has(m))m++;if(m>R)throw Error("matching failure");
    if(Math.abs(m-Math.abs(g*base))>3*g+1)throw Error("rounding discrepancy");
    used.add(m);const sign=base<0?-1:1;tau.set(w.join(','),sign*m);tau.set(w.map(x=>-x).join(','),-sign*m);out.assigned_absolute_labels++;
  }
  const actual=sites.map((_,i)=>tau.get(sites.map((__,j)=>i===j?1:0).join(',')));
  for(const w of words){
    const actualSum=w.reduce((a,x,i)=>a+x*actual[i],0);
    if(Math.abs(tau.get(w.join(','))-actualSum)>4*(3*g+1))throw Error("relabeled site comparison");
    out.protected_principal_tests++;
  }
  out.packet_rows++;
 }
 return out;
}

console.log(JSON.stringify(checkFractionalRounding(),null,2));
