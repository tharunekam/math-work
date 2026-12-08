function audit(){
  let seed=0x1632020;function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
  function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
  function rank(rows,n){let a=rows.slice(),r=0;for(let c=0;c<n;c++){let i=r;while(i<a.length&&!(a[i]&(1<<c)))i++;if(i===a.length)continue;[a[r],a[i]]=[a[i],a[r]];for(let j=r+1;j<a.length;j++)if(a[j]&(1<<c))a[j]^=a[r];r++}return r}
  function form(n,z){let a=Array(n).fill(0),k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let b=z===undefined?(rng()&1):((z>>k)&1);k++;if(b){a[i]^=1<<j;a[j]^=1<<i}}return a}
  function add(a,b){return a.map((x,i)=>x^b[i])}
  function evalB(a,x,y){let z=0;for(let i=0;i<a.length;i++)if(x&(1<<i))z^=a[i];return parity(z&y)}
  function ker(a){let n=a.length,b=[];for(let x=1;x<(1<<n);x++)if(a.every(r=>!parity(r&x))&&rank([...b,x],n)>b.length)b.push(x);return b}
  function restr(a,b){return b.map(x=>b.reduce((r,y,j)=>r|(evalB(a,x,y)<<j),0))}
  function compose(b,c){return c.map(x=>b.reduce((v,y,i)=>v^((x&(1<<i))?y:0),0))}
  const stats={exhaustivePairs:0,randomPairs:0,strictPairs:0,affineFamilies:0,linearFamilies:0,compressionSteps:0,potentialChecks:0,finalForms:0,nontrivialSavings:0};
  function checkPair(a,m,ex){let n=a.length,b=ker(m),d=rank(restr(a,b),b.length),l=rank(a,n)+rank(add(a,m),n),r=2*d+rank(m,n);if(l<r)throw Error("rank inequality");stats[ex?"exhaustivePairs":"randomPairs"]++;if(l>r)stats.strictPairs++}
  for(let n=1;n<=4;n++){let t=1<<(n*(n-1)/2);for(let a=0;a<t;a++)for(let b=0;b<t;b++)checkPair(form(n,a),form(n,b),true)}
  for(let i=0;i<10000;i++){let n=5+rng()%6;checkPair(form(n),form(n),false)}
  for(let i=0;i<1200;i++){let n=2+rng()%9,k=1+rng()%6,lin=i%2===0;let offset=lin?Array(n).fill(0):form(n),family=[offset],gens=[];for(let j=0;j<k;j++){let g=form(n);gens.push(g);family=family.concat(family.map(a=>add(a,g)))}let orig=family.map(a=>a.slice()),basis=Array.from({length:n},(_,i)=>1<<i),N=family.length,initial=family.reduce((s,a)=>s+rank(a,n),0),sumBasis=gens.reduce((s,a)=>s+rank(a,n),0)/2;stats[lin?"linearFamilies":"affineFamilies"]++;
    while(true){let diff=family.map(a=>add(a,family[0])).sort((a,b)=>rank(b,b.length)-rank(a,a.length))[0],r=rank(diff,basis.length);if(!r)break;let old=family.reduce((s,a)=>s+rank(a,basis.length),0),b=ker(diff);if(b.length!==basis.length-r)throw Error("rank nullity");family=family.map(a=>restr(a,b));basis=compose(basis,b);let next=family.reduce((s,a)=>s+rank(a,basis.length),0);if(2*old<2*next+N*r)throw Error("potential");stats.compressionSteps++;stats.potentialChecks++}
    let b=ker(family[0]);basis=compose(basis,b);let cost=n-basis.length;if(cost*N>2*initial)throw Error("codim");for(let a of orig){if(restr(a,basis).some(x=>x!==0))throw Error("isotropy");stats.finalForms++}if(lin&&cost<sumBasis)stats.nontrivialSavings++;
  }
  return stats;
}
console.log(JSON.stringify(audit(),null,2));
