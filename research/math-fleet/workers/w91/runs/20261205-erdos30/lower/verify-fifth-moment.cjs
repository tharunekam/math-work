// Compare exact Hermite moments, cyclic window products, and candidate-gap ranks.
// Run with: node verify-fifth-moment.cjs
"use strict";
const {gcd, quadraticField, longestEmpty} = require("./verify-projection.cjs");

function analyze(p) {
  const f=quadraticField(p), {powers,order,add,sub,multiply:mul,divide:div}=f;
  const L=2*(p-1);
  const row={p,primitive_quartic:0,actual_fifth_site:0,rank_two_certificate:0,rank_mixed_certificate:0,rank_cubic_certificate:0,cubic_tested:0,rank_quartic_certificate:0,quartic_tested:0};
  function rank(vectors) {
    const a=vectors.map(v=>v.slice());
    if(a.length===0)return 0;
    let basis=0;
    for(let j=0;j<a[0].length && basis<a.length;j++) {
      let i=basis;
      while(i<a.length && a[i][j]===0)i++;
      if(i===a.length)continue;
      [a[basis],a[i]]=[a[i],a[basis]];
      for(let k=basis+1;k<a.length;k++){
        const ratio=div(a[k][j],a[basis][j]);
        for(let h=j;h<a[k].length;h++)a[k][h]=sub(a[k][h],mul(ratio,a[basis][h]));
      }
      basis++;
    }
    return basis;
  }
  for(let u=1;u<order;u++) {
    if(gcd(u,order)!==1)continue;
    const X=i=>powers[u*(i%order+order)%order];
    const t=add(X(1),X(p)), n=X(p+1);
    if((n*t*t-n*n-n-t)%p!==0 || (t*t*t-5*n*t+n+n*n)%p===0)continue;
    row.primitive_quartic++;
    const trace=z=>2*(z%p)%p, bar=z=>z%p+p*((p-Math.floor(z/p))%p);
    const weight=z=>(1-trace(z)+p)%p;
    const features=z=>[1,z,mul(z,z),mul(z,bar(z)),mul(mul(z,z),z),mul(mul(z,z),mul(z,z))];
    const vector=()=>[0,0,0,0,0,0];
    const addRow=(v,s,z)=>features(z).forEach((a,i)=>{v[i]=add(v[i],mul(s,a))});
    // P(s) may be supported on at most two candidate blocks under the short-gap hypothesis.
    const templates=[];
    for(const D of [L+1,L+5]){
      const d=X(D), z=div(sub(1,bar(d)),sub(d,bar(d)));
      let rel=1,valid=true,v=vector();
      for(let j=1;j<=D-L;j++){
        addRow(v,rel,mul(z,X(j)));
        if(j<D-L){
          const incoming=weight(mul(z,X(j+L))),outgoing=weight(mul(z,X(j)));
          if(incoming===0 || outgoing===0){valid=false;break}
          rel=div(mul(rel,incoming),outgoing);
        }
      }
      if(valid)templates.push(v);
    }
    // Independent phase enumeration using a product of the nonzero factors and a zero counter.
    const m=vector(), fac=Array.from({length:order},(_,i)=>weight(X(i)));
    let zero=0, unit=1;
    const insert=a=>{if(a===0)zero++;else unit=mul(unit,a)};
    const erase=a=>{if(a===0)zero--;else unit=div(unit,a)};
    for(let i=0;i<L;i++)insert(fac[i]);
    for(let i=0;i<order;i++){
      if(!zero)addRow(m,unit,X(i));
      erase(fac[i]);insert(fac[(i+L)%order]);
    }
    // Two omissions away from the four tails contribute only if they are one double direction.
    const Q=p+1, tails=[Q-4,Q-3,Q-2,Q-1], W=i=>X((p-1)*i);
    const sites=Array.from({length:L},(_,i)=>i);
    function* choose(values,count,start=0,prefix=[]){
      if(count===0){yield prefix;return}
      for(let i=start;i<=values.length-count;i++)
        yield* choose(values,count-1,i+1,[...prefix,values[i]]);
    }
    function* omissions(size){
      if(size===0){yield [];return}
      // Degree four is needed only at q=19, where direct enumeration is inexpensive.
      if(size===4){yield* choose(sites,size);return}
      // Partition by the first omitted singleton in the four tails.
      for(const h of tails){
        const others=sites.filter(i=>!tails.includes(i)||i>h);
        for(const rest of choose(others,size-1))yield [h,...rest];
      }
      // Without a singleton omission, a double node requires a complete paired direction.
      if(size>=2){
        for(let r=0;r<Q-4;r++){
          const others=sites.filter(i=>i!==r&&i!==r+Q&&!tails.includes(i));
          for(const rest of choose(others,size-2))yield [r,r+Q,...rest];
        }
      }
    }
    function hermiteMoment(a,b){
      let scalar=0;
      for(const omitted of omissions(a+b)){
        const nodes=[...tails,...omitted].map(W);
        let coefficient=0;
        for(const r of new Set(nodes)){
          if(nodes.filter(z=>z===r).length!==2)continue;
          const denominator=nodes.filter(z=>z!==r).reduce((acc,z)=>mul(acc,sub(r,z)),1);
          let numerator=1;
          for(let i=0;i<a;i++)numerator=mul(numerator,r);
          coefficient=add(coefficient,div(numerator,denominator));
        }
        const exponent=omitted.reduce((sum,j)=>sum+j,0);
        scalar=add(scalar,mul(X(-exponent),coefficient));
      }
      const term=mul(X(L*(L-1)/2),scalar);
      const result=sub(a+b===0?sub(0,1):0,a%2?sub(0,term):term);
      return result;
    }
    const hermite=[];
    function verifyMoment(a,b,index){
      const value=hermiteMoment(a,b);
      if(value!==m[index])throw Error("Divided-difference moment disagrees with the phase sum");
      hermite[index]=value;
    }
    verifyMoment(0,0,0);verifyMoment(1,0,1);verifyMoment(2,0,2);verifyMoment(1,1,3);
    function separates(cols){
      const cut=r=>cols.map(i=>r[i]);
      return rank([...templates,hermite].map(cut))>rank(templates.map(cut));
    }
    const e=separates([0,1,2]),h=separates([0,1,2,3]);
    const actual=longestEmpty(f,u)>=L+5;
    let cubic=h;
    if(!cubic){
      row.cubic_tested++;
      verifyMoment(3,0,4);
      cubic=separates([0,1,2,4]);
    }
    let quartic=cubic;
    if(!quartic && 4<p-1){
      row.quartic_tested++;
      verifyMoment(4,0,5);
      quartic=separates([0,1,2,4,5]);
    }
    if(quartic&&!actual)throw Error("False fifth-site certificate");
    if(cubic)row.rank_cubic_certificate++;
    if(quartic)row.rank_quartic_certificate++;
    if(e)row.rank_two_certificate++;
    if(h)row.rank_mixed_certificate++;
    if(actual)row.actual_fifth_site++;
    if(h&&!actual)throw Error("Invalid moment certificate");
  }
  return row;
}

const rows=[];
for(let p=5;p<=199;p+=2)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))rows.push(analyze(p));
const total=key=>rows.reduce((n,r)=>n+r[key],0);
console.log(JSON.stringify({field_count:rows.length,generator_count:total("primitive_quartic"),actual_fifth_site:total("actual_fifth_site"),rank_two_certificate:total("rank_two_certificate"),rank_mixed_certificate:total("rank_mixed_certificate"),rank_cubic_certificate:total("rank_cubic_certificate"),cubic_tested:total("cubic_tested"),rank_quartic_certificate:total("rank_quartic_certificate"),quartic_tested:total("quartic_tested"),false_positives:0,fields:rows},null,2));
