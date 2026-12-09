const check=(limit) => {
  const rows = [];
  const mod = (n,m) => ((n % m) + m) % m;
  for (let q=2; q<=limit; q++){
    let prime=true;
    for (let d=2; d*d<=q; d++) if (q%d===0){prime=false;break;}
    if(!prime) continue;
    let a=0,b=1; const residues=[];
    do {
      residues.push(a); [a,b]=[b,(a+b)%q];
    } while (a!==0 || b!==1);
    const period = residues.length;
    const rank = residues.findIndex((x,i)=>i>0 && x===0);
    const r = rank===-1 ? period : rank;
    const f = n => residues[n%period];
    const possible=new Map();
    for(let j=0; j<period; j++){
      const step=f(6*j+12); if(step)continue;
      const start=(f(6*j+11)+f(3*j+4)**2)%q;
      if(mod(start*start-4,q)*mod(25*start*start-196,q)%q!==0)throw Error('quartic');
      if(!possible.has(start))possible.set(start,j);
    }
    const other = r%2===1 ? mod(-2,q) : Array.from({length:q},(_,i)=>i).find(x=>mod(5*x-(r%4===2?14:-14),q)===0);
    const expected = [...new Set([2%q,other])].sort((a,b)=>a-b);
    const observed=[...possible.keys()].sort((a,b)=>a-b);
    if(expected.join(',')!==observed.join(','))throw Error('rank classification '+q);
    if(q>=5 && observed.length!==2)throw Error('nondegeneracy');
    rows.push({q,period,rank:r,expected,first_parameters:observed.map(x=>possible.get(x))});
  }
  return {largest_prime:rows.at(-1).q,count:rows.length,largest_period:Math.max(...rows.map(x=>x.period)),odd_rank:rows.filter(x=>x.rank%2).length,rank_two_mod_four:rows.filter(x=>x.rank%4===2).length,rank_zero_mod_four:rows.filter(x=>x.rank%4===0).length,rows};
};
console.log(JSON.stringify(check(9973),null,2));
