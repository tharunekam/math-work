import {profiles,values,prim,excludePos,triangle} from './profile-arithmetic.mjs';
const absI=x=>x<0n?-x:x;
function gcdI(a,b){a=absI(a);b=absI(b);while(b)[a,b]=[b,a%b];return a}

const gcdCache=new Map(),residues=new Map(),used=new Set();let maxDepth=0;
function gpoly(f,q){
 const key=f+'|'+q;
 if(gcdCache.has(key))return gcdCache.get(key);
 function norm(a){while(a.length&&!a.at(-1))a.pop();if(!a.length)return a;let n=a.reduce(gcdI,0n);if(a.at(-1)<0n)n=-n;return a.map(x=>x/n)}
 let a=norm(f.map(BigInt)),b=norm(q.map(BigInt));
 while(b.length){if(a.length<b.length){[a,b]=[b,a];continue}const z=a.length-b.length,h=b.at(-1),k=a.at(-1);
 a=norm(a.map((x,i)=>h*x-(i<z?0n:k*b[i-z])));}
 const r=a.map(Number);if(r.some(x=>!Number.isSafeInteger(x)))throw Error('gcd overflow');gcdCache.set(key,r);return r;
}
function quo(f,p){let a=f.map(BigInt),b=p.map(BigInt),v=Array(f.length-p.length+1).fill(0n);
 while(a.length>=b.length){const z=a.length-b.length;if(a.at(-1)%b.at(-1))throw Error('nonintegral quotient');
 let k=a.at(-1)/b.at(-1);v[z]=k;for(let j=0;j<b.length;j++)a[z+j]-=k*b[j];while(a.length&&!a.at(-1))a.pop();}
 if(a.length)throw Error('nonzero remainder');let v1=v.map(Number);if(v1.some(x=>!Number.isSafeInteger(x)))throw Error('quotient overflow');
 return prim(v1);
}
const rows=Array.from({length:27},(_,k)=>k);
function checkShape(shape) {
  const model=values(profiles(...shape)),r={shape,cases:0,zeroDen:0,seeds:0,sign:0,screen:0,residue:0,splits:0};
  for(const i of rows) for(let j=0;j<i;j++) for(const a of [1]) {
    const bank=model.bank(i,j,a);r.cases++;
    if(!bank.e.length) {r.zeroDen++;continue;}
    const pairs=new Map();
    function pair(p,q) {
      const k=27*p+q;
      if(!pairs.has(k)) pairs.set(k,bank.label(p,q));
      return pairs.get(k);
    }
    function screen(test) {
      const pool=rows.filter(k=>test(bank.hit[k]));
      if(!pool.includes(i)||!pool.includes(j)) return false;
      const edge=(u,v)=>pair(u,v).some(test),cross=(u,v)=>pair(u,v).slice(2).some(test);
      const common=pool.filter(k=>k!==i&&k!==j&&edge(i,k)&&edge(j,k));
      return common.length>=4&&triangle(common,edge)&&triangle(pool,cross);
    }
    if(screen(p=>!p.length)) throw Error('generic solution');
    const generic=rows.filter(k=>!bank.hit[k].length),seeds=new Map();
    function addSeed(p) {if(p.length){const f=prim(p);seeds.set(String(f),f);}}
    bank.hit.forEach(addSeed);
    for(const p of generic) for(const q of generic) pair(p,q).forEach(addSeed);
    const seen=new Set();r.seeds+=seeds.size;
    function rootPass(f,fuel) {
      maxDepth=Math.max(maxDepth,12-fuel);
      if(!fuel) throw Error('exhausted split fuel');
      const key=String(f),m=key+';'+fuel;
      if(seen.has(m)) return;
      seen.add(m);
      if(excludePos(f)) {r.sign++;return;}
      let factor;
      if(!screen(q=>{
        if(!q.length)return true;
        const g=gpoly(f,q);
        if(g.length>1&&g.length<f.length)factor=g;
        return g.length>1;
      })) {r.screen++;return;}
      if(!factor) {r.residue++;residues.set(key,(residues.get(key)||0)+1);return;}
      used.add(key);r.splits++;
      for(const child of [factor,quo(f,factor)]) rootPass(child,fuel-1);
    }
    for(const f of seeds.values()) rootPass(f,12);
  }
  return r;
}
const out=checkShape([3,3,3]);const answer={out,residues:Object.fromEntries(residues),maxDepth,gcds:gcdCache.size};
if(Object.keys(answer.residues).sort().join('|')!==['-2,1','-3,1','-3,2'].sort().join('|'))throw Error('unexpected surviving polynomial');
console.log(JSON.stringify(answer,null,2));