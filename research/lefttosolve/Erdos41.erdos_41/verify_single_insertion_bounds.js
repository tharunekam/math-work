function checkInsertionBounds() {
  function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
  function closed(h) {
    if(h===2) return 3;
    if(h===6) return 30;
    if(h%2) return (3*h*h+1)/4;
    return 3*(h/2)**2+(h%4===0?1:4);
  }
  const farey=[];
  for(let h=2;h<=256;h++) {
    let min=Infinity, pair=null;
    for(let b=1;b<h;b++) for(let f=Math.max(1,h-b);f<h;f++) {
      if(gcd(b,f)!==1) continue;
      const value=h*(b+f)-b*f;
      if(value<min) { min=value; pair=[b,f]; }
    }
    if(min!==closed(h)) throw Error('denominators at '+h);
    if(h<=16||h===256) farey.push([h,min,pair]);
  }
  let forests=0, comparisons=0, unary=0, nonunary=0, pairs=0;
  function visit(row,start,tripleSums) {
    forests++;
    const inputs=new Map(), outputs=new Set(); let pairOutput=null;
    const A=new Set(row);
    for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++) {
      const value=row[i]+row[j];
      if(A.has(value)) {
        if(pairOutput!==null) throw Error('two positive pair outputs');
        pairOutput=value; pairs++;
      }
      for(let k=j;k<row.length;k++) {
        comparisons++;
        const d=value+row[k]; if(!A.has(d)) continue;
        if(outputs.has(d)) throw Error('duplicate output');
        outputs.add(d);
        const support=[...new Set([row[i],row[j],row[k]])];
        for(const x of support) {
          if(inputs.has(x)) throw Error('overlapping inputs');
          inputs.set(x,d);
        }
        if(support.length===1) unary++; else nonunary++;
      }
    }
    for(let x=start;x<=32;x++) {
      const fresh=[3*x];
      for(let i=0;i<row.length;i++) {
        fresh.push(2*x+row[i]);
        for(let j=i;j<row.length;j++) fresh.push(x+row[i]+row[j]);
      }
      if((new Set(fresh)).size!==fresh.length || fresh.some(z=>tripleSums.has(z))) continue;
      fresh.forEach(z=>tripleSums.add(z));
      row.push(x);visit(row,x+1,tripleSums);row.pop();
      fresh.forEach(z=>tripleSums.delete(z));
    }
  }
  visit([],1,new Set());
  for(let L=1;L<=120;L++) {
    let numerator=0n;
    for(let k=1;k<=L;k++) numerator+=BigInt((k%2?1:-1)*(L-k+1))*3n**BigInt(L-k);
    const rhs=BigInt(4*L+1)*3n**BigInt(L)-(L%2?-1n:1n);
    if(16n*numerator!==rhs) throw Error('unary payment at '+L);
  }
  return {command:'node verify_single_insertion_bounds.js',farey_orders_tested:255,farey_examples:farey,
    all_positive_B3_subsets_of_1_to_32:forests,unordered_triples_checked:comparisons,unary_equations:unary,
    nonunary_equations:nonunary,positive_pair_outputs:pairs,unary_expectation_chain_lengths_tested:120};
}
console.log(JSON.stringify(checkInsertionBounds(), null, 2));
