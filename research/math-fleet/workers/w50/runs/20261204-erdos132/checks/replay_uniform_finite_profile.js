function runReplay(){
 const points=Array.from({length:9},(_,i)=>[i%3,Math.floor(i/3)]);
 const primes=[11,13,17];
 const records=new Map(); let configs=0, checks=0,repChecks=0, negative=0;
 function lab(P,mod=0){return P.flatMap(a=>P.map(b=>{const s=(a[0]-b[0])**2+(a[1]-b[1])**2;return mod?s%mod:s;}))}
 function code(a){return a.map(x=>a.map(y=>x===y?'1':'0').join('')).join('')}
 for(let w=0;w<9**4;w++){let t=w,P=[];for(let i=0;i<4;i++){P.push(points[t%9]);t=Math.floor(t/9)}
 const a=lab(P),c=code(a);configs++;
 if(!records.has(c))records.set(c,P);
 if(code(lab(records.get(c)))!==c)throw Error('representative');
 repChecks+=a.length*a.length;
 for(const p of primes){if(code(lab(P,p))!==c)throw Error('good prime');checks+=a.length*a.length;}
 if(code(lab(P,2))!==c)negative++;
 }
 for(const [c,P] of records)for(const p of primes)if(code(lab(P,p))!==c)throw Error('common prime');
 if(!negative)throw Error('missing bad-characteristic example');
 return {configurations:configs,distinct_codes:records.size,representative_pair_comparisons:repChecks,good_prime_pair_comparisons:checks,common_prime_representative_checks:records.size*primes.length,bad_characteristic_collisions:negative,primes,failures:0};
}
console.log(JSON.stringify(runReplay(),null,2));
