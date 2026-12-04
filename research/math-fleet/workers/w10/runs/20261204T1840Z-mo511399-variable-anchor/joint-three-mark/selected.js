// The norm projection is unchanged. Factor each coefficient difference separately
// to avoid trial division on their product.
const fs = require('node:fs');
const vm = require('node:vm');
const path = require('node:path');
const src = fs.readFileSync(path.join(__dirname,'check-models.js'),'utf8');
const needle='ds=radDiv((c-a)*(c-b))';
if(src.split(needle).length!==2) throw Error('unexpected historical engine');
function splitSquarefree(x,y) {
  const primes = new Set();
  for (let n of [x,y]) {
    n=n<0n?-n:n;
    for(let p=2n;p*p<=n;p+=p===2n?1n:2n) {
      if(n%p===0n) primes.add(p);
      while(n%p===0n)n/=p;
    }
    if(n>1n)primes.add(n);
  }
  const divisors=[1n];
  for(const p of primes)divisors.push(...divisors.map(d=>p*d));
  return divisors;
}
const models=[[1n,50n,88151n],[1n,50n,94099601n],[11n,50n,53515288261n]];
const env={splitSquarefree,models};
vm.createContext(env);
const script=src.replace(needle,'ds=splitSquarefree(c-a,c-b)')+
  '\nJSON.stringify(models.map(A=>fullABC(A,10n**100n)),(_,v)=>typeof v==="bigint"?v.toString():v,2)';
process.stdout.write(vm.runInContext(script,env,{timeout:120000})+'\n');
