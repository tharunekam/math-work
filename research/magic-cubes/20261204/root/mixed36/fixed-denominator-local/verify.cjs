"use strict";

const denominatorLists = require("./denominators.cjs");
const {createHash} = require("node:crypto");

function directResidues(covers, moduli) {
  const results = [];
  for (const [p,m] of moduli) {
    const reduce = a => ((a % m) + m) % m;
    const cubes = new Set();
    const roots = Array.from({length:m}, () => []);
    for (let a=0; a<m; a++) {
      roots[a**3 % m].push(a);
      for (let b=0; b<m; b++) {
        const real = reduce(a**3 - 3*a*b*b + b**3);
        const imaginary = reduce(3*a*b*(a-b));
        cubes.add(real*m + imaginary);
      }
    }
    const allowed = covers.map(([g,lambda,...representatives]) => {
      const tables = representatives.map(([c,d], index) => {
        const table = new Uint8Array(m*m);
        const scale = index === 2 ? g : 1;
        for (const key of cubes) {
          const u = Math.floor(key/m), v = key % m;
          const x = reduce(-d*u - (c-d)*v);
          const y = reduce(c*u - d*v);
          if (x % p !== 0 || y % p !== 0) {
            table[reduce(scale*x)*m + reduce(scale*y)] = 1;
          }
        }
        return table;
      });
      const permitted = [];
      for (let q=0; q<m; q++) {
        if (p === 3 && Number(q % p === 0) !== lambda) continue;
        if (g % p === 0 && q % p === 0) continue;
        let exists = false;
        for (let x=0; x<m && !exists; x++) {
          if (x % p === 0 && q % p === 0) continue;
          const ys = roots[reduce(x**3 + 721*(q**3 % m))];
          const zs = roots[reduce(x**3 + 35929*(q**3 % m))];
          for (const y of ys) {
            if (!tables[0][x*m+y]) continue;
            for (const z of zs) {
              if (tables[1][x*m+z] && tables[2][y*m+z]) {
                exists = true;
                break;
              }
            }
            if (exists) break;
          }
        }
        if (exists) permitted.push(q);
      }
      return permitted;
    });
    results.push({p,m,allowed});
  }
  return results;
}

function scanUnitQ(upper, qLists) {
  const covers=[[3,[9,-2],[33,-2],[11,-3]],[2,[16,-15],[34,-15],[17,-8]],[1,[1,-1],[1,-1],[1,-1]]];
  const mod=(x,p)=>(x%p+p)%p;
  function pw(a,n,p) {let s=1; for(a=mod(a,p);n;n=Math.floor(n/2)){if(n%2)s=s*a%p; a=a*a%p;}return s}
  function twoPw(a,b,n,p) {let c=1,d=0;a=mod(a,p);b=mod(b,p);while(n){if(n%2)[c,d]=[mod(c*a-d*b,p),mod(c*b+d*a-d*b,p)];[a,b]=[mod(a*a-b*b,p),mod(2*a*b-b*b,p)];n=Math.floor(n/2)}return c*p+d}
  const bad=new Uint8Array(upper+1);
  for(let p=2;p*p<=upper;p++)if(!bad[p])for(let j=p*p;j<=upper;j+=p)bad[j]=1;
  const mandatory=[], restrictions=[], qRows=qLists.map(a=>a.slice());
  for(let p=5;p<=upper;p+=2){
    if(bad[p])continue;
    const split=p%3===1, roots=Array.from({length:p},()=>[]), inv=new Int32Array(p);
    for(let x=0;x<p;x++){roots[x*x%p*x%p].push(x);if(x)inv[x]=pw(x,p-2,p)}
    const chars=new Int32Array(p);
    let t=1;
    if(split) {
      for(let x=1;x<p;x++){chars[x]=pw(x,(p-1)/3,p);if(t===1&&chars[x]!==1)t=x;}
    }
    const qrep=split?[1,t,t*t%p]:[1], signs=split?[chars[t],chars[t]*chars[t]%p]:[],permits=[];
    for(const [ci,[g,...ds]] of covers.entries()){
      const hit=qrep.map(()=>false);
      const tests=ds.map(([a,b],k)=>{
        const G=k===2?g:1;
        if(split){const ch=signs.map(w=>chars[mod(G*(a+b*w),p)]);
          return (x,y,Q)=>{for(let e=0;e<2;e++){
            const f=mod(Q*mod(y-signs[e]*x,p),p);
            if(f!==0 && (ch[e]===0 || chars[f]!==ch[e]))return false;
          }return true;};
        }
        const exp=(p*p-1)/3, need=twoPw(G*a,G*b,exp,p), allowed=new Uint8Array(p);
        for(let s=0;s<p;s++)allowed[s]=Number(twoPw(s,-1,exp,p)===need);
        return (x,y,Q)=>x ? allowed[y*inv[x]%p]!==0 : y!==0 && need===p;
      });
      for(let x=0;x<p&&!hit.every(Boolean);x++){
        const x3=x*x%p*x%p;
        for(const y of roots[(x3+721)%p])for(const z of roots[(x3+35929)%p]){
          if((x===0 && (y===0 || z===0)) ||(y===0 && z===0))continue;
          for(let h=0;h<qrep.length;h++)if(!hit[h] && tests[0](x,y,qrep[h])&&tests[1](x,z,qrep[h])&&tests[2](y,z,qrep[h]))hit[h]=true;
        }
      }
      if(ci<2&&!hit[0])throw Error('Known unit seed removed at '+p);
      if(ci===2&&!hit.some(Boolean))mandatory.push(p);
      const b=qRows[ci].length, accepted=new Set(qrep.filter((_,h)=>hit[h]).map(Q=>split?chars[Q]:1));
      qRows[ci]=qRows[ci].filter(q=>q%p===0 || accepted.has(split?chars[q%p]:1));
      if(b!==qRows[ci].length)restrictions.push([ci,p,qRows[ci].length]);
      permits.push(hit.map(Number));
    }
  }
  return {upper,mandatory,restrictions,remaining:qRows};
}

function verify(sha256) {
  const num = denominatorLists();
  const covers = [
    [3,0,[9,-2],[33,-2],[11,-3]],
    [2,0,[16,-15],[34,-15],[17,-8]],
    [1,1,[1,-1],[1,-1],[1,-1]]
  ];
  const stages = [[3,81],[11,11],[19,19],[73,73],[109,109],[127,127]];
  const local = directResidues(covers,stages);
  let pending=num.q;
  const counts=[];
  for (const rec of local) {
    pending = pending.map((list,i)=>{
      const permitted=new Set(rec.allowed[i]);
      return list.filter(q=>permitted.has(q%rec.m));
    });
    counts.push({modulus:rec.m, remaining:pending.map(a=>a.length)});
  }
  if(pending.some(a=>a.length)) throw Error('A candidate survives');
  const finiteField=scanUnitQ(600, [[],[],[]]);
  const mandatory=finiteField.mandatory;
  // Recheck the independent normalized-unit test on the claimed mandatory primes by directly
  // cubing all ring residues and testing every q, without using a character table.
  const direct=directResidues([covers[2]], mandatory.map(p=>[p,p]));
  if(direct.some(r=>r.allowed[0].length!==1 || r.allowed[0][0]!==0))
    throw Error('A nonzero q survives a mandatory prime');
  const forced=mandatory.reduce((v,p)=>v*BigInt(p),18n);
  const digest = list=>list.length ? sha256(list.join('\n')+'\n') : null;
  return {target:'smallest strip (2,15), (9,16), (33,34)',inclusive_q_bound:1e12,
    categories:['XY only','XZ only','YZ only','three distinct'],
    first_four_split_primes:num.firstFour, prime_limits:num.limits,
    radical_counts:num.cores.map(a=>a.length), radical_sha256:num.cores.map(digest),
    q_counts:num.q.map(a=>a.length), q_sha256:num.q.map(digest),
    direct_fixed_q_counts:counts, infinity_required_primes_5_through_600:mandatory,
    infinity_required_divisor:String(forced),
    final_cover_counts:pending.map(a=>a.length), root_solved:false};
}

const digest = s => createHash("sha256").update(s).digest("hex");
console.log(JSON.stringify(verify(digest),null,2));
