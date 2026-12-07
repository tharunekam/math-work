"use strict";

// Oriented split-prime tests. T holds the three ordered Eisenstein representatives.
function scan(T,max,limits) {const D=721,E=35929,F=35208;const mod=(x,p)=>((x%p)+p)%p;function pw(x,e,p){let z=1;x=mod(x,p);while(e){if(e%2)z=z*x%p;x=x*x%p;e=Math.floor(e/2)}return z}
const bad=new Uint8Array(max+1);for(let i=2;i*i<=max;i++)if(!bad[i])for(let j=i*i;j<=max;j+=i)bad[j]=1;
const out=T.map(()=>[[],[],[],[]]);for(let p=7;p<=max;p+=6){if(bad[p])continue;let u=1;for(let t=2;u===1;t++)u=pw(t,(p-1)/3,p);const roots=[u,u*u%p];const embeddings=roots.map(a=>{let k=mod(-(Math.round((a*a+a+1)/p)%p)*pw(2*a+1,p-2,p),p);return [a,a+p*k]});for(let j=0;j<T.length;j++){const [g,...coeffs]=T[j];if(limits[j].every(v=>p>v))continue;for(let C=0;C<4;C++){if(p>limits[j][C])continue;let ok=false;for(let r of roots){let [R,S]=[[1,r],[r,1],[r,r],[r,r*r%p]][C];let ychar=null,match=true;for(let h=0;h<3&&match;h++){let [A,B,n,G]=[[1,R,D,1],[1,S,E,1],[R,S,F,g]][h];for(let [a,a2] of embeddings){let [b,c]=coeffs[h];let delta=b+c*a2,vd=0;while(delta%p===0){delta/=p;vd++}let constVal=mod(B-a*A,p),v=0;if(!constVal){while(n%p===0){v++;n/=p}constVal=(n%p)*pw((3*(a*a%p)%p)*(A*A%p)%p,p-2,p)%p}
  if(v%3!==vd%3){match=false;break}let ch=pw((mod(delta,p)*G%p)*pw(constVal,p-2,p),(p-1)/3,p);if(ychar===null)ychar=ch;else if(ychar!==ch){match=false;break}
}}if(match){ok=true;break}}if(ok)out[j][C].push(p)}}}return out}

function assemble(b,ix){if(b.some(a=>!a.length))return [[],[]];const M=1000000000000,cores=new Set,qset=new Set;function walk(i,x,used){if(i===4){cores.add(x);return;}let spare=1;for(let j=i+1;j<4;j++)spare*=b[j][0];for(let p of b[i]){if(x*p*spare>M)break;if(used.includes(p))continue;walk(i+1,x*p,[...used,p])}}walk(0,1,[]);for(let n of cores){let step=(ix===2?6:1)*n;for(let q=step;q<=M;q+=step){if(ix===2||(q%2!==0&&q%3!==0))qset.add(q)}}return [[...cores].sort((a,b)=>a-b),[...qset].sort((a,b)=>a-b)]}

function denominatorLists() {
  const covers = [
    [3, [9,-2],[33,-2],[11,-3]],
    [2, [16,-15],[34,-15],[17,-8]],
    [1, [1,-1],[1,-1],[1,-1]]
  ];
  // Four witnesses are sufficient per category: only three other categories can occupy a smaller prime.
  const prefixLimit = 28627;
  const prefix = scan(covers, prefixLimit, covers.map(() => Array(4).fill(prefixLimit)));
  const firstFour = prefix.map(rows => rows.map(row => {
    if (row.length < 4) throw Error('Insufficient prime prefix');
    return row.slice(0,4);
  }));
  function leastProduct(rows) {
    let best=Infinity;
    function visit(i,product,used) {
      if (i===rows.length) {best=Math.min(best,product); return;}
      for (const p of rows[i]) {
        if (!used.includes(p)) visit(i+1, product*p, [...used,p]);
      }
    }
    visit(0,1,[]);
    return best;
  }
  const limits=firstFour.map(rows => rows.map((_,i) =>
    Math.floor(1e12 / leastProduct(rows.filter((_,j)=>i!==j)))));
  const lastPrime = Math.max(...limits.flat());
  if (lastPrime > 1300000) throw Error('Unsupported numerical range');
  const all=scan(covers,lastPrime,limits);
  const data = all.map((rows,i) => assemble(rows,i));
  return {firstFour,limits,cores:data.map(x=>x[0]),q:data.map(x=>x[1])};
}

module.exports = denominatorLists;
